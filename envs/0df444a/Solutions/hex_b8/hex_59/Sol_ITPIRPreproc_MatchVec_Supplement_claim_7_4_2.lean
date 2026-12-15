-- Prove2me | solution 1 for ITPIRPreproc.MatchVec.Supplement.claim_7_4_2
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-15T20:04:27.845629+00:00
-- url     : https://prove2.me/submissions/26f50558-b956-41ff-a790-4d4f5923df2a

import Mathlib
import Definitions.hex_30.hex_e1.Def_ITPIRPreproc_MatchVec_Supplement_Majority

open scoped ENNReal

section

namespace ITPIRPreproc.MatchVec.Supplement
open scoped ENNReal
noncomputable section
namespace Decoder

private theorem lookup_payload {A : Type} [DecidableEq A] [BEq A] [LawfulBEq A] (D : A → Bool) (p : A) (L : List A) :
    List.lookup p (L.zip (L.map D)) = if p∈L then some (D p) else none := by
  induction L with
  | nil => simp [List.lookup]
  | cons a xs ih =>
    by_cases h : a=p
    · subst a; simp
    · simp [List.lookup_cons,h,Ne.symm h,show (p == a)=false from beq_eq_false_iff_ne.mpr (Ne.symm h),ih]

private theorem check_answers {A : Type} [DecidableEq A] [BEq A] [LawfulBEq A] (D : A → Bool) (L others : List A)
    (ok : (others.map (fun p => List.lookup p (L.zip (L.map D)))).all Option.isSome) :
    (others.map (fun p => List.lookup p (L.zip (L.map D)))).map (fun o => o.getD false) = others.map D := by
  rw [List.map_map]; apply List.map_congr_left; intro p hp
  have h := List.all_eq_true.mp ok _ (List.mem_map.mpr ⟨p,hp,rfl⟩)
  by_cases mem : p∈L <;> simp [Function.comp_def,lookup_payload,mem] at *

private theorem cancel (a b c : Bool) : ((a ^^ b) ^^ (a ^^ c)) = (b ^^ c) := by decide +revert

private theorem xor_except {A : Type} [DecidableEq A] (D : A → Bool) (p : A) (L : List A) (nd : L.Nodup) :
    (xorList (L.map D) ^^ xorList ((L.filter (fun a => decide (a≠p))).map D)) =
      (if p∈L then D p else false) := by
  induction L with
  | nil => simp [xorList]
  | cons a xs ih =>
    obtain ⟨hn,hn'⟩ := List.nodup_cons.mp nd
    by_cases eq : a=p
    · subst a
      have all : xs.filter (fun a => decide (a≠p))=xs :=
        List.filter_eq_self.mpr (fun x hx => by simp; exact fun e => hn (e ▸ hx))
      rw [List.filter_cons_of_neg (by simp),all]; simp [xorList,Bool.xor_assoc]
    · simp only [List.map_cons,List.filter_cons,decide_eq_true_eq,if_pos eq]
      change ((D a ^^ xorList (xs.map D)) ^^ (D a ^^ xorList _)) = _
      rw [cancel,ih hn']; simp [Ne.symm eq]

/-- Pointwise: conditional on compatibility, every non-erasure from the
published decoder equals the requested database bit, even for an arbitrary query. -/
theorem pointwise {h H : ℕ} (σ : Seed h H) (D : MDB h) (i : MPos h) (R : Key h H)
    (compat : majSel σ R i) (p : Key h H × Bool) :
    majOutcome σ D i R p = some (D i.1 i.2) ∨ majOutcome σ D i R p = none := by
  classical
  let pos (a : Fin (2^h)) : MPos h := (a,selCol σ R a)
  let payload (x : MPos h) := D x.1 x.2
  let rows := List.finRange (2^h)
  let L := enumReported σ p.1
  let O := rows.filterMap (fun a => if pos a=i then none else some (pos a))
  have hi : pos i.1=i := Prod.ext rfl compat
  have inj : Function.Injective pos := fun _ _ eq => congrArg Prod.fst eq
  have eqpos (a) : pos a=i ↔ a=i.1 := by rw [← hi]; exact inj.eq_iff
  have rest : O=(rows.filter (fun a => decide (a≠i.1))).map pos := by
    change rows.filterMap _ = _
    simp_rw [eqpos]
    generalize rows = l
    induction l with
    | nil => rfl
    | cons a xs ih => by_cases ha : a=i.1 <;> simp [eqpos,ha,ih]
  have cancelAll : (majHint σ D R ^^ xorList (O.map payload))=D i.1 i.2 := by
    rw [rest,List.map_map]
    change (xorList (rows.map (payload ∘ pos)) ^^ xorList _)=_
    rw [xor_except _ _ _ (List.nodup_finRange _),if_pos (by simp [rows])]
    exact congrArg payload hi
  obtain ⟨Q,u⟩ := p
  cases u with
  | false => exact Or.inr rfl
  | true =>
    by_cases short : 8 * 2 ^ h < L.length
    · right; simp only [majOutcome,majAnswer,show 8 * 2 ^ h < (enumReported σ Q).length from short,if_true]; rfl
    · simp only [majOutcome,majAnswer,show ¬8 * 2 ^ h < (enumReported σ Q).length from short,if_false,Prod.fst,Prod.snd]
      change (if (O.map (fun q => List.lookup q (L.zip (L.map payload)))).all Option.isSome then
        some (majHint σ D R ^^ xorList ((O.map (fun q => List.lookup q (L.zip (L.map payload)))).map
          (fun o => o.getD false))) else none) = some _ ∨ _
      split
      next ok => left; rw [check_answers payload L O ok,cancelAll]
      next no => right; change (if _ then _ else _) = none; rw [if_neg no]

theorem compatible_exists {h H : ℕ} (σ : Seed h H) (i : MPos h) : (majCompat σ i).Nonempty := by
  classical
  let R : Key h H := fun t j => i.2 t * rowVec σ i.1 j
  refine ⟨R,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
  unfold majSel selCol
  funext t
  have prod (j : Fin (dim H)) : ((R t j : ℤˣ) : ℤ) * (rowVec σ i.1 j : ℤ) = (i.2 t : ℤ) := by
    dsimp [R]; have v := Int.units_eq_one_or (rowVec σ i.1 j)
    rcases v with h|h <;> simp [h]
  have inner : ip (R t) (rowVec σ i.1) = (dim H : ℤ) * (i.2 t : ℤ) := by
    simp [ip,prod]
  have dpos : 0<(dim H : ℤ) := by unfold dim; positivity
  rw [inner]
  rcases Int.units_eq_one_or (i.2 t) with hb|hb <;> simp [hb,dpos,dim] <;> nlinarith [show 0≤(H:ℤ)^14 by positivity]

end Decoder

theorem majority_decoder_sound {h H : ℕ} (σ : Seed h H) (D : MDB h) (i : MPos h) :
    avgOver (majCompat σ i) (fun R => (majQuery σ i R).toOuterMeasure
        {p | majOutcome σ D i R p = some (D i.1 i.2) ∨ majOutcome σ D i R p = none}) = 1 := by
  classical
  have certain (R : Key h H) (hr : R∈majCompat σ i) : (majQuery σ i R).toOuterMeasure
        {p | majOutcome σ D i R p = some (D i.1 i.2) ∨ majOutcome σ D i R p = none}=1 := by
    have allSet : {p | majOutcome σ D i R p = some (D i.1 i.2) ∨ majOutcome σ D i R p = none}=Set.univ := Set.eq_univ_of_forall (Decoder.pointwise σ D i R (Finset.mem_filter.mp hr).2)
    rw [allSet,PMF.toOuterMeasure_apply,Set.indicator_univ]; exact PMF.tsum_coe _
  unfold avgOver
  rw [Finset.sum_congr rfl certain]
  have ne := (Decoder.compatible_exists σ i).card_pos.ne'
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]; exact ENNReal.inv_mul_cancel (by exact_mod_cast ne) (by simp)

end
end ITPIRPreproc.MatchVec.Supplement

end

section

namespace ITPIRPreproc.MatchVec.Supplement
open Finset
open scoped ENNReal
noncomputable section
namespace LabelCollision

variable {h H : ℕ}
private abbrev Lab := Fin (2^labelBits H)
private def replace (c : Coins h H) (t : Fin h) (k : Fin (dim H)) (z : Lab (H:=H)) : Coins h H :=
  (c.1,Function.update c.2.1 t (Function.update (c.2.1 t) k z),c.2.2)

private theorem restore (c : Coins h H) (t : Fin h) (k : Fin (dim H)) (z : Lab (H:=H)) :
    replace (replace c t k z) t k (c.2.1 t k) = c := by
  rcases c with ⟨a,L,b⟩
  simp [replace,Function.update_self,Function.update_idem,Function.update_eq_self]

private def tieEquiv (t : Fin h) (i j : Fin (dim H)) (ne : i≠j) :
    Coins h H ≃ {c : Coins h H // c.2.1 t i=c.2.1 t j} × Lab (H:=H) where
  toFun c := (⟨replace c t i (c.2.1 t j),by simp [replace,ne.symm]⟩,c.2.1 t i)
  invFun p := replace p.1.val t i p.2
  left_inv c := restore .. 
  right_inv := by
    rintro ⟨⟨c,hc⟩,z⟩
    apply Prod.ext
    · apply Subtype.ext
      change replace (replace c t i z) t i ((replace c t i z).2.1 t j)=c
      have eq : (replace c t i z).2.1 t j=c.2.1 t i := by simpa [replace,ne.symm] using hc.symm
      rw [eq]; exact restore ..
    · simp [replace]

private theorem tie_count (t : Fin h) (i j : Fin (dim H)) (ne : i≠j) :
    (univ.filter fun c : Coins h H => c.2.1 t i=c.2.1 t j).card * 2^labelBits H = Fintype.card (Coins h H) := by
  simpa [Fintype.card_prod,Fintype.card_subtype] using (Fintype.card_congr (tieEquiv t i j ne)).symm

theorem count_bound (h H : ℕ) :
    (univ.filter (Collision (h:=h) (H:=H))).card * 2^labelBits H ≤
      h*(dim H)^2*Fintype.card (Coins h H) := by
  classical
  let T := Fin h × Fin (dim H) × Fin (dim H)
  let F (t : T) := univ.filter fun c : Coins h H => t.2.1≠t.2.2 ∧ c.2.1 t.1 t.2.1=c.2.1 t.1 t.2.2
  have sub : univ.filter (Collision (h:=h) (H:=H)) ⊆ univ.biUnion F := by
    intro c hc; obtain ⟨t,i,j,ne,eq⟩ := (mem_filter.mp hc).2
    exact mem_biUnion.mpr ⟨(t,i,j),mem_univ _,mem_filter.mpr ⟨mem_univ _,ne,eq⟩⟩
  have single (t : T) : (F t).card*2^labelBits H ≤ Fintype.card (Coins h H) := by
    rcases t with ⟨t,i,j⟩; by_cases ne : i=j
    · simp [F,ne]
    · simpa [F,ne] using (tie_count (H:=H) t i j ne).le
  calc
    _ ≤ (∑ t : T,(F t).card)*2^labelBits H :=
      Nat.mul_le_mul_right _ ((card_le_card sub).trans (card_biUnion_le ..))
    _ = ∑ t : T,(F t).card*2^labelBits H := Finset.sum_mul ..
    _ ≤ ∑ _t : T,Fintype.card (Coins h H) := sum_le_sum fun t _ => single t
    _ = _ := by simp [T,pow_two]

theorem fail_law (σ : Seed h H) (i : MPos h) (R : Key h H) :
    (majQuery σ i R).toOuterMeasure {p | p.2=false} =
      ((univ.filter (Collision (h:=h) (H:=H))).card:ℝ≥0∞)/Fintype.card (Coins h H) := by
  classical
  rw [majQuery,PMF.toOuterMeasure_map_apply]
  have eq : queryMap σ i R ⁻¹' {p | p.2=false} = {c | Collision c} := by
    ext c; by_cases hc : Collision c <;> simp [queryMap,hc]
  rw [eq,PMF.toOuterMeasure_uniformOfFintype_apply]
  congr 2; exact Fintype.card_subtype _

/-- Claim 7.4.2(3), independent of the target, key and seed. -/
theorem fail_probability (h H : ℕ) (hH : h+64≤H) (σ : Seed h H) :
    ∃ p : ℝ≥0∞, p≤1/16 ∧ ∀ (i : MPos h) (R : Key h H), (majQuery σ i R).toOuterMeasure {p | p.2=false}=p := by
  classical
  refine ⟨_,?_,fun i R => fail_law σ i R⟩
  have Hpos : 1≤H := by omega
  have base : 16*h ≤ 2^(H^2) := by
    have hle : h+4 ≤ H^2 := by nlinarith [Nat.zero_le ((H-1)^2)]
    calc
      _ ≤ 16*2^h := Nat.mul_le_mul_left _ (Nat.le_of_lt (Nat.lt_two_pow_self))
      _ = 2^(h+4) := by rw [pow_add]; ring
      _ ≤ _ := Nat.pow_le_pow_right (by decide) hle
  have dpos : 1≤dim H := by unfold dim; omega
  have params : 16*(h*(dim H)^2) ≤ 2^labelBits H := by
    unfold labelBits; rw [pow_add]
    calc
      _ = (16*h)*(dim H)^2 := by ring
      _ ≤ _ := Nat.mul_le_mul base ((Nat.pow_le_pow_right dpos (show 2≤4 by decide)).trans (Nat.le_pow_clog (by decide : 1<2) _))
  have total := count_bound h H
  let a := (univ.filter (Collision (h:=h) (H:=H))).card
  let c := Fintype.card (Coins h H)
  have canc : 16*a ≤ c := by
    refine Nat.le_of_mul_le_mul_right (c:=2^labelBits H) ?_ (by positivity)
    calc
      _ = 16*(a*2^labelBits H) := by ring
      _ ≤ 16*(h*(dim H)^2*c) := Nat.mul_le_mul_left _ total
      _ ≤ _ := by simpa [mul_assoc,mul_left_comm,mul_comm] using Nat.mul_le_mul_right c params
  change (a:ℝ≥0∞)/(c:ℝ≥0∞) ≤ 1/16
  have nz : (c:ℝ≥0∞) ≠ 0 := by dsimp [c]; simp [Fintype.card_ne_zero]
  rw [ENNReal.div_le_iff nz (by simp)]
  rw [show (1/(16:ℝ≥0∞))*(c:ℝ≥0∞)=(c:ℝ≥0∞)/16 by rw [one_div,div_eq_mul_inv,mul_comm], ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)]
  simpa [mul_comm] using (show ((16:ℝ≥0∞)*a) ≤ c by exact_mod_cast canc)

end LabelCollision
end
end ITPIRPreproc.MatchVec.Supplement

end

section

namespace ITPIRPreproc.MatchVec.Supplement
open Finset
open scoped ENNReal
noncomputable section
namespace MajorityPrivacy

variable {h H : ℕ}
private abbrev Bad := {c : Coins h H // Collision c}
private abbrev Fixed (q : Key h H) := {c : Coins h H // Collision c ∧ c.2.2=q}

private def fresh (q : Key h H) : Bad (h:=h) (H:=H) ≃ Fixed q × Key h H where
  toFun c := (⟨(c.val.1,c.val.2.1,q),c.property,rfl⟩,c.val.2.2)
  invFun p := ⟨(p.1.val.1,p.1.val.2.1,p.2),p.1.property.1⟩
  left_inv _ := rfl
  right_inv := by rintro ⟨⟨⟨c,l,k⟩,hc,hk⟩,q'⟩; cases hk; rfl

theorem uniform_on_failure (σ : Seed h H) (i : MPos h) (R q : Key h H) :
    (majQuery σ i R).toOuterMeasure {p | p.1=q ∧ p.2=false} =
      (majQuery σ i R).toOuterMeasure {p | p.2=false} * (Fintype.card (Key h H):ℝ≥0∞)⁻¹ := by
  classical
  simp only [majQuery,PMF.toOuterMeasure_map_apply]
  have left : queryMap σ i R ⁻¹' {p | p.1=q ∧ p.2=false} = {c | Collision c ∧ c.2.2=q} := by
    ext c; by_cases hc : Collision c <;> simp [queryMap,hc]
  have right : queryMap σ i R ⁻¹' {p | p.2=false} = {c | Collision c} := by
    ext c; by_cases hc : Collision c <;> simp [queryMap,hc]
  rw [left,right,PMF.toOuterMeasure_uniformOfFintype_apply,PMF.toOuterMeasure_uniformOfFintype_apply]
  let K := (Fintype.card (Key h H):ℝ≥0∞)
  let C := (Fintype.card (Coins h H):ℝ≥0∞)
  have law : (Fintype.card (Bad (h:=h) (H:=H)):ℝ≥0∞) = (Fintype.card (Fixed q):ℝ≥0∞)*K := by
    dsimp [K]; exact_mod_cast (Fintype.card_congr (fresh q)).trans (Fintype.card_prod _ _)
  change (Fintype.card (Fixed q):ℝ≥0∞)/C = (Fintype.card (Bad (h:=h) (H:=H)):ℝ≥0∞)/C*K⁻¹
  rw [law,div_eq_mul_inv,div_eq_mul_inv]
  have finite : K≠⊤ := by simp [K]
  have ne : K≠0 := by dsimp [K]; simp [Fintype.card_ne_zero]
  rw [mul_right_comm _ K,mul_assoc,ENNReal.mul_inv_cancel ne finite,mul_one]

private theorem split_event {A : Type} [Fintype A] (p : PMF (A×Bool)) (f : A → Prop) :
    p.toOuterMeasure {o | f o.1} = p.toOuterMeasure {o | f o.1 ∧ o.2=true} +
      p.toOuterMeasure {o | f o.1 ∧ o.2=false} := by
  classical
  simp only [PMF.toOuterMeasure_apply_fintype,← Finset.sum_add_distrib]
  apply sum_congr rfl; rintro ⟨a,b⟩ _; cases b <;> by_cases h : f a <;> simp [Set.indicator,h]

/-- Both probability statements of Claim 7.4.2 follow from conditional uniformity
on success, since the failure branch draws a separate uniform key. -/
theorem marginal_of_ok (σ : Seed h H) (i : MPos h) (q : Key h H)
    (ok : avgOver (majCompat σ i) (fun R => (majQuery σ i R).toOuterMeasure {p | p.1=q ∧ p.2=true}) =
        avgOver (majCompat σ i) (fun R => (majQuery σ i R).toOuterMeasure {p | p.2=true}) *
          (Fintype.card (Key h H):ℝ≥0∞)⁻¹) :
    avgOver (majCompat σ i) (fun R => (majQuery σ i R).toOuterMeasure {p | p.1=q}) =
      (Fintype.card (Key h H):ℝ≥0∞)⁻¹ := by
  classical
  let S := majCompat σ i
  let K := (Fintype.card (Key h H):ℝ≥0∞)⁻¹
  let p := majQuery σ i
  have ne : (S.card:ℝ≥0∞) ≠ 0 := by exact_mod_cast (Decoder.compatible_exists σ i).card_pos.ne'
  have norm (R : Key h H) : (p R).toOuterMeasure {o | o.2=true}+(p R).toOuterMeasure {o | o.2=false}=1 := by
    have h := (split_event (p R) (fun _ => True)).symm
    simp only [true_and] at h
    exact h.trans (((p R).toOuterMeasure_apply_eq_one_iff _).mpr (by intro x _; trivial))
  unfold avgOver at ok ⊢
  have split (R : Key h H) : (majQuery σ i R).toOuterMeasure {o | o.1=q} =
      (majQuery σ i R).toOuterMeasure {o | o.1=q ∧ o.2=true} +
        (majQuery σ i R).toOuterMeasure {o | o.2=false} * (Fintype.card (Key h H):ℝ≥0∞)⁻¹ :=
    (split_event (majQuery σ i R) (fun a => a=q)).trans (congrArg (_ + ·) (uniform_on_failure σ i R q))
  simp_rw [split]
  rw [sum_add_distrib,mul_add,ok,← sum_mul,← mul_assoc,← add_mul,← mul_add,← sum_add_distrib]
  change (S.card:ℝ≥0∞)⁻¹ * (∑ R ∈ S, ((p R).toOuterMeasure {o | o.2=true}+(p R).toOuterMeasure {o | o.2=false})) * K = K
  simp_rw [norm]; simp only [sum_const,nsmul_eq_mul,mul_one,ENNReal.inv_mul_cancel ne (by simp),one_mul]

end MajorityPrivacy

theorem claim_7_4_2_of_uniform_on_ok (h H : ℕ) (hh : 3≤h) (hH : h+64≤H) (σ : Seed h H)
    (uniform : ∀ (i : MPos h) (q : Key h H),
      avgOver (majCompat σ i) (fun R => (majQuery σ i R).toOuterMeasure {p | p.1=q ∧ p.2=true}) =
      avgOver (majCompat σ i) (fun R => (majQuery σ i R).toOuterMeasure {p | p.2=true}) *
        (Fintype.card (Key h H):ℝ≥0∞)⁻¹) :
    (∀ (i : MPos h) (q : Key h H),
      avgOver (majCompat σ i) (fun R => (majQuery σ i R).toOuterMeasure {p | p.1=q}) =
      (Fintype.card (Key h H):ℝ≥0∞)⁻¹) ∧
    (∀ (i : MPos h) (q : Key h H),
      avgOver (majCompat σ i) (fun R => (majQuery σ i R).toOuterMeasure {p | p.1=q ∧ p.2=true}) =
      avgOver (majCompat σ i) (fun R => (majQuery σ i R).toOuterMeasure {p | p.2=true}) *
        (Fintype.card (Key h H):ℝ≥0∞)⁻¹) ∧
    (∃ pfail : ℝ≥0∞,pfail≤1/16 ∧ ∀ (i : MPos h) (R : Key h H), R∈majCompat σ i →
       (majQuery σ i R).toOuterMeasure {p | p.2=false}=pfail) := by
  obtain ⟨p,b,law⟩ := LabelCollision.fail_probability h H hH σ
  exact ⟨fun i q => MajorityPrivacy.marginal_of_ok σ i q (uniform i q),uniform, p,b,fun i R _ => law i R⟩

end
end ITPIRPreproc.MatchVec.Supplement

end

section

namespace ITPIRPreproc.MatchVec.Supplement
open Finset
noncomputable section
namespace MajorityFlip

/-- With distinct labels, selecting by the number of strictly smaller labels
selects exactly the requested number of members, capped at the set size. -/
theorem rank_count {A B : Type} [DecidableEq A] [LinearOrder B] (S : Finset A)
    (label : A → B) (inj : Function.Injective label) (F : ℕ) :
    (S.filter fun i => (S.filter fun j => label j<label i).card < F).card = min S.card F := by
  classical
  let R (i : A) := S.filter fun j => label j<label i
  have before (i : S) : (R i).card < S.card := by
    apply card_lt_card; apply (ssubset_iff_of_subset (filter_subset ..)).mpr
    exact ⟨i,i.property,by simp [R]⟩
  let rank (i : S) : Fin S.card := ⟨(R i).card,before i⟩
  have strict (i j : S) (lt : label i<label j) : rank i<rank j := by
    change (R i).card < (R j).card
    apply card_lt_card
    have sub : R i ⊆ R j := by
      intro a ha; obtain ⟨hin,hl⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨hin,hl.trans lt⟩
    exact (ssubset_iff_of_subset sub).mpr ⟨i,mem_filter.mpr ⟨i.property,lt⟩,by simp [R]⟩
  have bij : Function.Bijective rank := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr; refine ⟨?_,by simp⟩
    intro i j eq; rcases lt_trichotomy (label i) (label j) with lt|eq'|gt
    · exact False.elim ((strict i j lt).ne eq)
    · exact Subtype.ext (inj eq')
    · exact False.elim ((strict j i gt).ne eq.symm)
  rw [← Fin.card_filter_val_lt]
  apply card_bij (fun i hi => rank ⟨i,(mem_filter.mp hi).1⟩)
  · intro i hi; exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
  · intro i hi j hj eq; exact congrArg Subtype.val (bij.1 eq)
  · intro j hj; obtain ⟨i,hi⟩ := bij.2 j
    refine ⟨i,mem_filter.mpr ⟨i.property,?_⟩,hi⟩
    exact (show (rank i).val < F from hi ▸ (mem_filter.mp hj).2)

private theorem contribution (x b v : ℤˣ) :
    (b:ℤ)*(x:ℤ)*(v:ℤ)=2*(if x=b*v then (1:ℤ) else 0)-1 := by
  rcases Int.units_eq_one_or x with hx|hx <;> rcases Int.units_eq_one_or b with hb|hb <;>
    rcases Int.units_eq_one_or v with hv|hv <;> simp [hx,hb,hv]

/-- Under distinct labels and a nonnegative oriented target margin, flipping
the designated coordinates negates the target margin exactly. -/
theorem flip_margin {h H : ℕ} (σ : Seed h H) (i : MPos h) (R : Key h H)
    (L : Fin h → Fin (dim H) → Fin (2^labelBits H)) (t : Fin h)
    (inj : Function.Injective (L t)) (compatible : 0 ≤ (i.2 t:ℤ)*ip (R t) (rowVec σ i.1)) :
    (i.2 t:ℤ)*ip (flipBlock σ i R L t) (rowVec σ i.1) = -((i.2 t:ℤ)*ip (R t) (rowVec σ i.1)) := by
  classical
  let b := i.2 t
  let v := rowVec σ i.1
  let S := univ.filter fun k => R t k = b*v k
  let margin := (b:ℤ)*ip (R t) v
  let F := margin.toNat
  let T := S.filter fun k => (S.filter fun j => L t j < L t k).card < F
  have ident : margin = 2*(S.card:ℤ)-dim H := by
    dsimp [margin,ip]; rw [mul_sum]
    simp_rw [← mul_assoc,contribution]
    rw [sum_sub_distrib, ← mul_sum]
    simp [S,Finset.sum_boole]
  have bound := S.card_le_univ
  have pos : 0 ≤ margin := compatible
  have cast : (F:ℤ)=margin := Int.toNat_of_nonneg pos
  have sz : T.card=F := by
    rw [show T.card=min S.card F from rank_count S (L t) inj F,min_eq_right]
    simp only [Fintype.card_fin] at bound; omega
  have choose (j : Fin (dim H)) : flipBlock σ i R L t j = if j∈T then -(R t j) else R t j := by
    simp [flipBlock,T,F,S,b,v,margin,filter_filter]
  have delta (j : Fin (dim H)) :
      (b:ℤ)*((flipBlock σ i R L t j):ℤ)*(v j:ℤ) =
      (b:ℤ)*(R t j:ℤ)*(v j:ℤ)-2*(if j∈T then (1:ℤ) else 0) := by
    rw [choose]; by_cases jt : j∈T
    · have same := (mem_filter.mp (mem_filter.mp jt).1).2
      change R t j=b*v j at same
      have one : (b:ℤ)*(R t j:ℤ)*(v j:ℤ)=1 := by rw [contribution,if_pos same]; norm_num
      simp [jt]; linarith
    · simp [jt]
  change (b:ℤ)*ip (flipBlock σ i R L t) v = -margin
  unfold ip; rw [mul_sum]; simp_rw [← mul_assoc,delta]; rw [sum_sub_distrib,← mul_sum]
  have old : ∑ j,(b:ℤ)*(R t j:ℤ)*(v j:ℤ)=margin := by simp [margin,ip,mul_sum,mul_assoc]
  rw [old]; simp [Finset.sum_boole,sz]; omega

end MajorityFlip
end
end ITPIRPreproc.MatchVec.Supplement

end

section

namespace ITPIRPreproc.MatchVec.Supplement.Sampler
open scoped ENNReal
noncomputable section

theorem no_tie {H : ℕ} (r v : Fin (dim H) → ℤˣ) : ip r v ≠ 0 := by
  let n (j) : ℤ := if r j*v j= -1 then 1 else 0
  have atom (j) : (r j : ℤ)*(v j : ℤ)=1-2*n j := by
    rcases Int.units_eq_one_or (r j) with hr|hr <;>
      rcases Int.units_eq_one_or (v j) with hv|hv <;> simp [n,hr,hv]
  have eq : ip r v=(dim H:ℤ)-2*∑ j,n j := by
    simp [ip,atom,Finset.sum_sub_distrib,Finset.mul_sum]
  rw [eq]; unfold dim; push_cast; omega

end
end ITPIRPreproc.MatchVec.Supplement.Sampler

end

section

section

section

namespace ITPIRPreproc.MatchVec.Supplement.MajorityFlip
open Finset
noncomputable section

variable {A B : Type} [Fintype A] [DecidableEq A] [LinearOrder B] [Fintype B]

/-- Positive support after the F smallest positive labels have been flipped. -/
def retained (S : Finset A) (label : A ↪ B) (F : ℕ) :=
  S.filter fun i => F ≤ (S.filter fun j => label j < label i).card

theorem retained_size (S : Finset A) (label : A ↪ B) (F : ℕ) :
    (retained S label F).card = S.card-F := by
  have p := rank_count S label label.injective F
  have q := card_filter_add_card_filter_not (s:=S) (fun i => (S.filter fun j => label j < label i).card < F)
  simp only [not_lt] at q
  unfold retained; omega

private def transport (e : Equiv.Perm A) (S : Finset A) := S.map e.toEmbedding

private theorem mem_transport (e : Equiv.Perm A) (S : Finset A) (i : A) :
    e i ∈ transport e S ↔ i∈S := by simp [transport]

private theorem retained_transport (e : Equiv.Perm A) (S : Finset A) (l : A ↪ B) (F : ℕ) :
    retained (transport e S) (e.symm.toEmbedding.trans l) F = transport e (retained S l F) := by
  ext j; obtain ⟨i,rfl⟩ := e.surjective j
  rw [mem_transport]
  have ranks : ((transport e S).filter fun j => l (e.symm j) < l (e.symm (e i))) =
      transport e (S.filter fun j => l j < l i) := by
    ext a; obtain ⟨k,rfl⟩ := e.surjective a
    simp only [mem_filter,mem_transport,e.symm_apply_apply]
  simp only [retained,mem_filter,mem_transport,Function.Embedding.trans_apply,Equiv.coe_toEmbedding,ranks]
  simp [transport]

private theorem move_support (S T : Finset A) (h : S.card=T.card) :
    ∃ e : Equiv.Perm A,transport e S=T := by
  classical
  let f : S ≃ T := Fintype.equivOfCardEq (by simpa using h)
  let g : {i : A // i∉S} ≃ {i : A // i∉T} := Fintype.equivOfCardEq (by
    simp only [Fintype.card_subtype_compl,Fintype.card_coe,h])
  let e := Equiv.subtypeCongr f g
  refine ⟨e,?_⟩
  ext j; obtain ⟨i,rfl⟩ := e.surjective j
  rw [mem_transport]
  by_cases hi : i∈S
  · have act : e i=(f ⟨i,hi⟩).val := by simp [e,Equiv.subtypeCongr,Equiv.sumCompl_symm_apply_of_pos hi]
    rw [act]; exact iff_of_true hi (f ⟨i,hi⟩).property
  · have act : e i=(g ⟨i,hi⟩).val := by simp [e,Equiv.subtypeCongr,Equiv.sumCompl_symm_apply_of_neg hi]
    rw [act]; exact iff_of_false hi (g ⟨i,hi⟩).property

abbrev Layer (A : Type) [Fintype A] (k : ℕ) := {S : Finset A // S.card=k}

private def relabel (e : Equiv.Perm A) (k : ℕ) :
    (Layer A k × (A ↪ B)) ≃ (Layer A k × (A ↪ B)) where
  toFun x := (⟨transport e x.1.val,by simpa [transport] using x.1.property⟩,e.symm.toEmbedding.trans x.2)
  invFun x := (⟨transport e.symm x.1.val,by simpa [transport] using x.1.property⟩,e.toEmbedding.trans x.2)
  left_inv := by rintro ⟨⟨s,hs⟩,l⟩; apply Prod.ext <;> simp [transport,Finset.map_map] <;> ext <;> simp
  right_inv := by rintro ⟨⟨s,hs⟩,l⟩; apply Prod.ext <;> simp [transport,Finset.map_map] <;> ext <;> simp

/-- Equal-sized target supports have exactly equal numbers of input-support/label pairs. -/
theorem equal_fibers (k F : ℕ) (S T : Finset A) (eq : S.card=T.card) :
    (univ.filter fun p : Layer A k × (A ↪ B) => retained p.1.val p.2 F=S).card =
    (univ.filter fun p : Layer A k × (A ↪ B) => retained p.1.val p.2 F=T).card := by
  classical
  obtain ⟨e,rfl⟩ := move_support S T eq
  let a := relabel (B:=B) e k
  have law (x : Layer A k × (A ↪ B)) : retained (a x).1.val (a x).2 F=transport e (retained x.1.val x.2 F) :=
    retained_transport .. 
  apply card_bij (fun x _ => a x)
  · intro x hx; exact mem_filter.mpr ⟨mem_univ _,(law x).trans (congrArg _ (mem_filter.mp hx).2)⟩
  · intro x _ y _ xy; exact a.injective xy
  · intro y hy; obtain ⟨x,rfl⟩ := a.surjective y
    refine ⟨x,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
    have h := (law x).symm.trans (mem_filter.mp hy).2
    ext i; simpa only [← mem_transport e _ i,h]

end
end ITPIRPreproc.MatchVec.Supplement.MajorityFlip

end

section

namespace ITPIRPreproc.MatchVec.Supplement.MajorityFlip
open Finset
noncomputable section
variable {A B : Type} [Fintype A] [DecidableEq A] [LinearOrder B] [Fintype B]

/-- Each prescribed reflected support has exactly one label space's worth of
preimages when inputs range over the positive-majority weight layer. -/
theorem reflected_fiber (k : ℕ) (upper : k ≤ Fintype.card A) (majority : Fintype.card A ≤ 2*k)
    (T : Finset A) (size : T.card=Fintype.card A-k) :
    (univ.filter fun x : Layer A k × (A ↪ B) => retained x.1.val x.2 (2*k-Fintype.card A)=T).card =
      Fintype.card (A ↪ B) := by
  classical
  let d := Fintype.card A
  let F := 2*k-d
  let out (p : Layer A k × (A ↪ B)) : Layer A (d-k) :=
    ⟨retained p.1.val p.2 F,by rw [retained_size,p.1.property]; dsimp [F,d]; omega⟩
  let N := (univ.filter fun x : Layer A k × (A ↪ B) => retained x.1.val x.2 F=T).card
  have one (y : Layer A (d-k)) : Fintype.card {x // out x=y}=N := by
    rw [Fintype.card_subtype]
    have eq (x : Layer A k × (A ↪ B)) : out x=y ↔ retained x.1.val x.2 F=y.val := Subtype.ext_iff
    simp only [eq]
    exact equal_fibers (B:=B) k F y.val T (y.property.trans size.symm)
  have cnt := Fintype.card_congr (Equiv.sigmaFiberEquiv out)
  rw [Fintype.card_sigma,Fintype.card_prod] at cnt
  simp_rw [one] at cnt
  have same : Fintype.card (Layer A (d-k))=Fintype.card (Layer A k) := by
    simp only [Layer,Fintype.card_finset_len]; exact Nat.choose_symm upper
  simp only [sum_const,card_univ,nsmul_eq_mul,same] at cnt
  have pos : 0<Fintype.card (Layer A k) := by
    rw [← same]; exact Fintype.card_pos_iff.mpr ⟨⟨T,size⟩⟩
  exact Nat.eq_of_mul_eq_mul_left pos cnt

/-- The positive support of the actual mission flipBlock is exactly the retained
support, including its dependence on the order of the labels. -/
theorem official_support {h H : ℕ} (σ : Seed h H) (i : MPos h) (R : Key h H)
    (L : Fin h → Fin (dim H) → Fin (2^labelBits H)) (t : Fin h)
    (inj : Function.Injective (L t)) :
    (univ.filter fun j => flipBlock σ i R L t j=i.2 t*rowVec σ i.1 j) =
    retained (univ.filter fun j => R t j=i.2 t*rowVec σ i.1 j) ⟨L t,inj⟩
      (((i.2 t:ℤ)*ip (R t) (rowVec σ i.1)).toNat) := by
  classical
  ext j
  have ne (x : ℤˣ) : -x≠x := by rcases Int.units_eq_one_or x with hx|hx <;> simp [hx]
  by_cases hj : R t j=i.2 t*rowVec σ i.1 j
  · simp [flipBlock,retained,Finset.filter_filter,hj,ne]
  · simp [flipBlock,retained,Finset.filter_filter,hj]

end
end ITPIRPreproc.MatchVec.Supplement.MajorityFlip

end

section
namespace ITPIRPreproc.MatchVec.Supplement.MajorityFlip
open Finset
noncomputable section
variable {A B : Type} [Fintype A] [DecidableEq A] [LinearOrder B] [Fintype B]
abbrev Positive (A : Type) [Fintype A] := {S : Finset A // Fintype.card A < 2*S.card}
abbrev Sample (A B : Type) [Fintype A] := Positive A × (A ↪ B) × Bool

def blockOut (x : Sample A B) : Finset A :=
  if x.2.2 then retained x.1.val x.2.1 (2*x.1.val.card-Fintype.card A) else x.1.val

private theorem reflSize (S : Positive A) (l : A ↪ B) :
    (retained S.val l (2*S.val.card-Fintype.card A)).card = Fintype.card A - S.val.card := by
  rw [retained_size]; have := S.property; have := S.val.card_le_univ; omega

/-- On distinct labels, a fair retain/flip coin makes the block output exactly
uniform over all sign supports. The common preimage count is the number of injective labelings. -/
theorem block_fiber (odd : Odd (Fintype.card A)) (T : Finset A) :
    Fintype.card {x : Sample A B // blockOut x=T} = Fintype.card (A ↪ B) := by
  classical
  by_cases hi : Fintype.card A < 2*T.card
  · let e : {x : Sample A B // blockOut x=T} ≃ (A ↪ B) := {
      toFun := fun x => x.val.2.1
      invFun := fun l => ⟨(⟨T,hi⟩,l,false),rfl⟩
      left_inv := by
        rintro ⟨⟨S,l,b⟩,he⟩
        cases b with
        | false => change S.val=T at he; cases S; cases he; rfl
        | true =>
          change retained S.val l _=T at he
          have hcard := reflSize S l
          rw [he] at hcard
          have := S.property; have := S.val.card_le_univ; omega
      right_inv := fun _ => rfl }
    exact Fintype.card_congr e
  · let k := Fintype.card A-T.card
    have tb := T.card_le_univ
    have kh : Fintype.card A < 2*k := by obtain ⟨q,hq⟩ := odd; dsimp [k]; omega
    let F := 2*k-Fintype.card A
    let V := {p : Layer A k × (A ↪ B) // retained p.1.val p.2 F=T}
    have key (x : Sample A B) (he : blockOut x=T) : x.1.val.card=k ∧ x.2.2=true := by
      rcases x with ⟨S,l,b⟩; cases b with
      | false => change S.val=T at he; exact (hi (he ▸ S.property)).elim
      | true =>
        change retained S.val l _=T at he
        have z := reflSize S l; rw [he] at z
        have := S.val.card_le_univ
        refine ⟨?_,rfl⟩; change S.val.card=k; dsimp [k]; omega
    let e : {x : Sample A B // blockOut x=T} ≃ V := {
      toFun := fun x => ⟨(⟨x.val.1.val,(key _ x.property).1⟩,x.val.2.1),by
        have he := x.property
        simpa only [blockOut,(key _ he).2,if_true,(key _ he).1,F] using he⟩
      invFun := fun y => ⟨(⟨y.val.1.val,by rw [y.val.1.property]; exact kh⟩,y.val.2,true),by
        simpa only [blockOut,if_true,y.val.1.property,F] using y.property⟩
      left_inv := by
        rintro ⟨⟨S,l,b⟩,he⟩; have z := (key _ he).2
        change b=true at z; cases z; rfl
      right_inv := fun _ => rfl }
    rw [Fintype.card_congr e]
    change Fintype.card {p : Layer A k × (A ↪ B) // retained p.1.val p.2 F=T}=_
    rw [Fintype.card_subtype]
    exact reflected_fiber k (Nat.sub_le ..) kh.le T (by dsimp [k]; omega)

end
end ITPIRPreproc.MatchVec.Supplement.MajorityFlip

end

end

section
namespace ITPIRPreproc.MatchVec.Supplement.MajorityFlip
open Finset
noncomputable section

variable {h H : ℕ}
abbrev Coord (H : ℕ) := Fin (dim H)
abbrev Label (H : ℕ) := Fin (2^labelBits H)

def supportEquiv (v : Coord H → ℤˣ) (b : ℤˣ) : (Coord H → ℤˣ) ≃ Finset (Coord H) where
  toFun r := univ.filter fun j => r j=b*v j
  invFun S j := if j∈S then b*v j else -(b*v j)
  left_inv r := by
    funext j; simp only [mem_filter,mem_univ,true_and]
    rcases Int.units_eq_one_or b with hb|hb <;> rcases Int.units_eq_one_or (v j) with hv|hv <;>
      rcases Int.units_eq_one_or (r j) with hr|hr <;> simp [hb,hv,hr]
  right_inv S := by
    ext j; simp only [mem_filter,mem_univ,true_and]
    by_cases hj : j∈S <;> rcases Int.units_eq_one_or b with hb|hb <;>
      rcases Int.units_eq_one_or (v j) with hv|hv <;> simp [hj,hb,hv]

theorem support_margin (v r : Coord H → ℤˣ) (b : ℤˣ) :
    (b:ℤ)*ip r v = 2*((supportEquiv v b r).card:ℤ)-dim H := by
  have term (j : Coord H) : (b:ℤ)*(r j:ℤ)*(v j:ℤ) = 2*(if r j=b*v j then (1:ℤ) else 0)-1 := by
    rcases Int.units_eq_one_or b with hb|hb <;> rcases Int.units_eq_one_or (v j) with hv|hv <;>
      rcases Int.units_eq_one_or (r j) with hr|hr <;> simp [hb,hv,hr]
  unfold ip; rw [mul_sum]; simp_rw [←mul_assoc,term]; rw [sum_sub_distrib,←mul_sum]
  simp [supportEquiv,Finset.sum_boole,Coord]

theorem tag_positive (v r : Coord H → ℤˣ) (b : ℤˣ) :
    (if 0 < ip r v then (1:ℤˣ) else -1)=b ↔ dim H < 2*(supportEquiv v b r).card := by
  have crit : 0 < (b:ℤ)*ip r v ↔ dim H < 2*(supportEquiv v b r).card := by rw [support_margin]; omega
  rw [← crit]
  have nz := Sampler.no_tie r v
  rcases Int.units_eq_one_or b with hb|hb <;> subst b <;> by_cases hp : 0 < ip r v <;>
    simp [hp] <;> omega

abbrev GoodInputs (σ : Seed h H) (i : MPos h) :=
  {x : {r : Key h H // majSel σ r i} × Coins h H // ¬Collision x.2}

private theorem labels_inj (c : Coins h H) : ¬Collision c ↔ ∀ t,Function.Injective (c.2.1 t) := by
  unfold Collision Function.Injective; grind

def inputEquiv (σ : Seed h H) (i : MPos h) :
    GoodInputs σ i ≃ (Fin h → Sample (Coord H) (Label H)) × Key h H where
  toFun x := (fun t =>
    (⟨supportEquiv (rowVec σ i.1) (i.2 t) (x.val.1.val t),
      by simpa only [Coord,Fintype.card_fin] using (tag_positive (rowVec σ i.1) (x.val.1.val t) (i.2 t)).mp (congrFun x.val.1.property t)⟩,
    ⟨x.val.2.2.1 t,(labels_inj _).mp x.property t⟩,x.val.2.1 t),x.val.2.2.2)
  invFun y := ⟨(⟨fun t => (supportEquiv (rowVec σ i.1) (i.2 t)).symm (y.1 t).1.val,by
    funext t; apply (tag_positive ..).mpr; rw [Equiv.apply_symm_apply]; simpa only [Coord,Fintype.card_fin] using (y.1 t).1.property⟩,
    (fun t => (y.1 t).2.2,fun t => (y.1 t).2.1,y.2)),(labels_inj _).mpr (fun t => (y.1 t).2.1.injective)⟩
  left_inv x := by apply Subtype.ext; apply Prod.ext <;> simp
  right_inv y := by apply Prod.ext; · funext t; apply Prod.ext <;> simp
                    · rfl

theorem blockOut_official (σ : Seed h H) (i : MPos h) (x : GoodInputs σ i) (t : Fin h) :
    blockOut ((inputEquiv σ i x).1 t) =
      supportEquiv (rowVec σ i.1) (i.2 t) ((queryMap σ i x.val.1.val x.val.2).1 t) := by
  let r := x.val.1.val
  let c := x.val.2
  let v := rowVec σ i.1
  let b := i.2 t
  let e := supportEquiv v b
  have nc : ¬Collision c := x.property
  change (if c.1 t then retained (e (r t)) ⟨c.2.1 t,(labels_inj _).mp nc t⟩ _ else e (r t)) =
    e ((queryMap σ i r c).1 t)
  by_cases hc : c.1 t
  · simp only [hc,if_true,queryMap,if_neg nc]
    have law := official_support σ i r c.2.1 t ((labels_inj _).mp nc t)
    rw [support_margin] at law
    have ar (n : ℕ) : (2*(n:ℤ)-(dim H:ℕ)).toNat=2*n-dim H := by omega
    have val : (((inputEquiv σ i) x).1 t).1.val = e (r t) := rfl
    rw [val]
    simp only [ar] at law
    change retained (e (r t)) _ (2*(e (r t)).card-Fintype.card (Coord H))=e (flipBlock σ i r c.2.1 t)
    rw [show Fintype.card (Coord H)=dim H from Fintype.card_fin _]
    exact law.symm
  · simp [queryMap,nc,hc]
end
end ITPIRPreproc.MatchVec.Supplement.MajorityFlip

end

section
namespace ITPIRPreproc.MatchVec.Supplement.MajorityFlip
open Finset
noncomputable section
variable {h H : ℕ} (σ : Seed h H) (i : MPos h)

def returned (x : GoodInputs σ i) : Key h H := (queryMap σ i x.val.1.val x.val.2).1

theorem key_fiber (q : Key h H) :
    Fintype.card {x : GoodInputs σ i // returned σ i x=q} =
      Fintype.card (Coord H ↪ Label H)^h * Fintype.card (Key h H) := by
  classical
  let T (t : Fin h) := supportEquiv (rowVec σ i.1) (i.2 t) (q t)
  let V (t : Fin h) := {z : Sample (Coord H) (Label H) // blockOut z=T t}
  let e := inputEquiv σ i
  have iff' (x : GoodInputs σ i) : returned σ i x=q ↔ ∀ t,blockOut ((e x).1 t)=T t := by
    constructor
    · intro eq t; rw [blockOut_official]; change supportEquiv _ _ (returned σ i x t)=_; rw [eq]
    · intro all; funext t; apply (supportEquiv (rowVec σ i.1) (i.2 t)).injective
      exact (blockOut_official σ i x t).symm.trans (all t)
  let E : {x : GoodInputs σ i // returned σ i x=q} ≃ (∀ t,V t) × Key h H := {
    toFun := fun x => (fun t => ⟨(e x.val).1 t,(iff' _).mp x.property t⟩,(e x.val).2)
    invFun := fun y => ⟨e.symm (fun t => (y.1 t).val,y.2),(iff' _).mpr (by simp only [Equiv.apply_symm_apply]; exact fun t => (y.1 t).property)⟩
    left_inv := by intro x; apply Subtype.ext; exact e.symm_apply_apply _
    right_inv := by intro y; apply Prod.ext
                    · funext t; apply Subtype.ext; simp
                    · simp }
  rw [Fintype.card_congr E, Fintype.card_prod,Fintype.card_pi]
  have odd : Odd (Fintype.card (Coord H)) := ⟨H^14,by rw [show Fintype.card (Coord H)=dim H from Fintype.card_fin _]; unfold dim; omega⟩
  have each (t : Fin h) : Fintype.card (V t) = Fintype.card (Coord H ↪ Label H) := block_fiber odd _
  simp_rw [each]; simp

end
end ITPIRPreproc.MatchVec.Supplement.MajorityFlip

end

section
namespace ITPIRPreproc.MatchVec.Supplement
open Finset MajorityFlip
open scoped ENNReal
noncomputable section
variable {h H : ℕ} (σ : Seed h H) (i : MPos h)
private abbrev Input := {r : Key h H // majSel σ r i} × Coins h H
private abbrev event (P : Key h H × Bool → Prop) (x : Input σ i) := P (queryMap σ i x.1.val x.2)

private theorem counting (P : Key h H × Bool → Prop) [DecidablePred P] :
    avgOver (majCompat σ i) (fun R => (majQuery σ i R).toOuterMeasure {p | P p}) =
      (↑(majCompat σ i).card:ℝ≥0∞)⁻¹ * (Fintype.card {x : Input σ i // event σ i P x}:ℝ≥0∞) /
      Fintype.card (Coins h H) := by
  classical
  let S := majCompat σ i
  let N (R : Key h H) := Fintype.card {c : Coins h H // P (queryMap σ i R c)}
  have mass (R : Key h H) : (majQuery σ i R).toOuterMeasure {p | P p} =
      (N R:ℝ≥0∞) / Fintype.card (Coins h H) := by
    rw [majQuery,PMF.toOuterMeasure_map_apply,PMF.toOuterMeasure_uniformOfFintype_apply]; congr 2
    exact Fintype.card_congr (Equiv.refl _)
  have cnt := Fintype.card_congr (Equiv.subtypeProdEquivSigmaSubtype (fun (r : {r : Key h H // majSel σ r i}) (c : Coins h H) => P (queryMap σ i r.val c)))
  rw [Fintype.card_sigma] at cnt
  have counts : Fintype.card {x : Input σ i // event σ i P x} = ∑ R ∈ S,N R := by
    rw [cnt]
    change (∑ r : {r : Key h H // majSel σ r i},N r.val)=_
    rw [← Finset.sum_attach S N]
    exact Fintype.sum_equiv (Equiv.subtypeEquivRight (fun r => (show majSel σ r i ↔ r∈S by simp [S,majCompat]))) _ _ (fun _ => rfl)
  unfold avgOver
  simp_rw [mass]
  rw [counts,Nat.cast_sum]; simp only [div_eq_mul_inv,← Finset.sum_mul,mul_assoc,S]

private theorem uniform_ok (q : Key h H) :
    avgOver (majCompat σ i) (fun R => (majQuery σ i R).toOuterMeasure {p | p.1=q ∧ p.2=true}) =
      avgOver (majCompat σ i) (fun R => (majQuery σ i R).toOuterMeasure {p | p.2=true}) *
        (Fintype.card (Key h H):ℝ≥0∞)⁻¹ := by
  classical
  let ret := returned σ i
  have ok (x : Input σ i) : (queryMap σ i x.1.val x.2).2=true ↔ ¬Collision x.2 := by
    by_cases hz : Collision x.2 <;> simp [queryMap,hz]
  let a : {x : Input σ i // (queryMap σ i x.1.val x.2).2=true} ≃ GoodInputs σ i :=
    Equiv.subtypeEquivRight ok
  let b : {x : Input σ i // (queryMap σ i x.1.val x.2).1=q ∧ (queryMap σ i x.1.val x.2).2=true} ≃
      {x : GoodInputs σ i // ret x=q} := {
    toFun := fun x => ⟨⟨x.val,(ok _).mp x.property.2⟩,x.property.1⟩
    invFun := fun x => ⟨x.val.val,x.property,(ok _).mpr x.val.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  let n := Fintype.card (Coord H ↪ Label H)^h * Fintype.card (Key h H)
  have num (z : Key h H) : Fintype.card {x : GoodInputs σ i // ret x=z}=n := key_fiber σ i z
  have total : Fintype.card (GoodInputs σ i) = Fintype.card (Key h H)*n := by
    have each (z : Key h H) : (univ.filter (fun x : GoodInputs σ i => ret x=z)).card=n := by
      simpa only [Fintype.card_subtype] using num z
    have sum := Finset.card_eq_sum_card_fiberwise (s:=univ) (t:=univ) (f:=ret) (fun x _ => mem_univ (ret x))
    simpa [each] using sum
  rw [counting σ i (fun p => p.1=q ∧ p.2=true),counting σ i (fun p => p.2=true),
      Fintype.card_congr a,Fintype.card_congr b,num,total]
  let K := (Fintype.card (Key h H):ℝ≥0∞)
  have nz : K≠0 := by simp [K]
  have fin : K≠⊤ := by simp [K]
  simp only [div_eq_mul_inv,Nat.cast_mul]
  change _ = _ * (K * _) * _ * K⁻¹
  rw [show ∀ x y z : ℝ≥0∞, x*(K*y)*z*K⁻¹=x*y*z*(K*K⁻¹) by intros; ac_rfl,
      ENNReal.mul_inv_cancel nz fin,mul_one]

theorem claim_7_4_2 (h H : ℕ) (hh : 3 ≤ h) (hH : h + 64 ≤ H) (σ : Seed h H) :
    (∀ (i : MPos h) (Q₀ : Key h H),
      avgOver (majCompat σ i) (fun R => (majQuery σ i R).toOuterMeasure {p | p.1 = Q₀}) =
        (Fintype.card (Key h H) : ℝ≥0∞)⁻¹) ∧
    (∀ (i : MPos h) (Q₀ : Key h H),
      avgOver (majCompat σ i)
          (fun R => (majQuery σ i R).toOuterMeasure {p | p.1 = Q₀ ∧ p.2 = true}) =
        avgOver (majCompat σ i) (fun R => (majQuery σ i R).toOuterMeasure {p | p.2 = true}) *
          (Fintype.card (Key h H) : ℝ≥0∞)⁻¹) ∧
    (∃ pfail : ℝ≥0∞, pfail ≤ 1 / 16 ∧
      ∀ (i : MPos h) (R : Key h H), R ∈ majCompat σ i →
        (majQuery σ i R).toOuterMeasure {p | p.2 = false} = pfail) :=
  claim_7_4_2_of_uniform_on_ok h H hh hH σ (uniform_ok σ)
end
end ITPIRPreproc.MatchVec.Supplement

end


end

open ITPIRPreproc.MatchVec ITPIRPreproc.MatchVec.Supplement
theorem solution (h H : ℕ) (hh : 3 ≤ h) (hH : h + 64 ≤ H) (σ : Seed h H) :
    (∀ (i : MPos h) (Q₀ : Key h H),
      avgOver (majCompat σ i) (fun R => (majQuery σ i R).toOuterMeasure {p | p.1 = Q₀}) =
        (Fintype.card (Key h H) : ℝ≥0∞)⁻¹) ∧
    (∀ (i : MPos h) (Q₀ : Key h H),
      avgOver (majCompat σ i)
          (fun R => (majQuery σ i R).toOuterMeasure {p | p.1 = Q₀ ∧ p.2 = true}) =
        avgOver (majCompat σ i) (fun R => (majQuery σ i R).toOuterMeasure {p | p.2 = true}) *
          (Fintype.card (Key h H) : ℝ≥0∞)⁻¹) ∧
    (∃ pfail : ℝ≥0∞, pfail ≤ 1 / 16 ∧
      ∀ (i : MPos h) (R : Key h H), R ∈ majCompat σ i →
        (majQuery σ i R).toOuterMeasure {p | p.2 = false} = pfail) := claim_7_4_2 h H hh hH σ
#print axioms solution
