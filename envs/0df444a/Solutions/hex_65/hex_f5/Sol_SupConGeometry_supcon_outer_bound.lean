-- Prove2me | solution 1 for SupConGeometry.supcon_outer_bound
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T19:12:58.383418+00:00
-- url     : https://prove2.me/submissions/351209bf-e26a-4928-82fb-c01e6e75c3a4

import Mathlib
import Definitions.hex_65.hex_07.Def_SupConGeometry_Basic

open Finset

namespace SupConGeometry

theorem _root_.solution {N K h b : ℕ} (hKh : K ≤ h + 1) (hb : 3 ≤ b)
    (ρ : ℝ) (hρ : 0 < ρ) (Z : Fin N → Rep h) (hZ : ∀ n, ‖Z n‖ = ρ) (Y : Fin N → Fin K) :
    (∑ l ∈ Icc 2 b, (l : ℝ) * (batchCountTotal Y b l : ℝ) *
        Real.log ((l : ℝ) - 1 + ((b : ℝ) - l) *
          Real.exp ((1 / (batchCountTotal Y b l : ℝ)) *
            ∑ y, ∑ B ∈ batchesWithCount Y b y l, sAux Z Y B y))) ≤ scLoss Z Y b ∧
    (scLoss Z Y b =
        ∑ l ∈ Icc 2 b, (l : ℝ) * (batchCountTotal Y b l : ℝ) *
          Real.log ((l : ℝ) - 1 + ((b : ℝ) - l) *
            Real.exp ((1 / (batchCountTotal Y b l : ℝ)) *
              ∑ y, ∑ B ∈ batchesWithCount Y b y l, sAux Z Y B y)) ↔
      (∃ α : ℝ, ∀ n m : Fin N, Y n = Y m → inner ℝ (Z n) (Z m) = α) ∧
      (∃ β : ℝ, ∀ n m : Fin N, Y n ≠ Y m → inner ℝ (Z n) (Z m) = β)) := by
  classical
  have innerBound (y : Fin K) (B : Sym (Fin N) b)
    (hB : 2 ≤ Multiset.card (batchClass Y (B : Multiset (Fin N)) y)) :
    ((batchClass Y (B : Multiset (Fin N)) y).map (fun i =>
        Real.log ((Multiset.card (batchClass Y (B : Multiset (Fin N)) y) : ℝ) - 1 +
          (Multiset.card (batchClassCompl Y (B : Multiset (Fin N)) y) : ℝ) *
            Real.exp (sInd Z Y B y i)))).sum ≤ scClassBatchLoss Z Y (B : Multiset (Fin N)) y ∧
    (scClassBatchLoss Z Y (B : Multiset (Fin N)) y =
        ((batchClass Y (B : Multiset (Fin N)) y).map (fun i =>
          Real.log ((Multiset.card (batchClass Y (B : Multiset (Fin N)) y) : ℝ) - 1 +
            (Multiset.card (batchClassCompl Y (B : Multiset (Fin N)) y) : ℝ) *
              Real.exp (sInd Z Y B y i)))).sum ↔
      ∀ i ∈ batchClass Y (B : Multiset (Fin N)) y,
        (∃ C : ℝ, ∀ j ∈ (batchClass Y (B : Multiset (Fin N)) y).erase i,
          inner ℝ (Z i) (Z j) = C) ∧
        (∃ D : ℝ, ∀ j ∈ batchClassCompl Y (B : Multiset (Fin N)) y, inner ℝ (Z i) (Z j) = D)) := by
    classical
    let S (T : Multiset (Fin N)) (f : Fin N → ℝ) := (T.map f).sum
    have affine (T : Multiset (Fin N)) (f : Fin N → ℝ) (a c : ℝ) :
        S T (fun j => a * f j + c) = a * S T f + T.card * c := by
      induction T using Multiset.induction_on with
      | empty => simp [S]
      | cons x t ih =>
        simp only [S, Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add,
          Nat.cast_one] at ih ⊢
        rw [ih]
        ring
    have compare (T : Multiset (Fin N)) (f g : Fin N → ℝ) (H : ∀ j ∈ T, f j ≤ g j) :
        S T f ≤ S T g ∧ (S T f = S T g ↔ ∀ j ∈ T, f j = g j) := by
      induction T using Multiset.induction_on with
      | empty => simp [S]
      | cons x t ih =>
        have hx := H x (by simp)
        obtain ⟨ht, he⟩ := ih (fun j hj => H j (by simp [hj]))
        simp only [S, Multiset.map_cons, Multiset.sum_cons] at *
        refine ⟨add_le_add hx ht, ?_⟩
        rw [Multiset.forall_mem_cons, ← he]
        constructor
        · intro e
          exact ⟨by linarith, by linarith⟩
        · rintro ⟨a,b⟩
          rw [a,b]
    have jensen (T : Multiset (Fin N)) (f : Fin N → ℝ) :
        let u := S T f / T.card
        T.card * Real.exp u ≤ S T (fun j => Real.exp (f j)) ∧
          (T.card * Real.exp u = S T (fun j => Real.exp (f j)) ↔
            ∃ c, ∀ j ∈ T, f j = c) := by
      dsimp only
      by_cases ht : T = 0
      · simp [ht,S]
      have hn : (T.card : ℝ) ≠ 0 := by exact_mod_cast ((Multiset.card_pos.mpr ht).ne')
      let u := S T f / T.card
      let g := fun j => Real.exp u * f j + Real.exp u * (1-u)
      have tan (j) : g j ≤ Real.exp (f j) := by
        have e := Real.add_one_le_exp (f j-u)
        have p := mul_le_mul_of_nonneg_left e (Real.exp_pos u).le
        rw [← Real.exp_add, show u + (f j-u) = f j by ring] at p
        dsimp [g]
        linarith
      have eqtan (j) : g j = Real.exp (f j) ↔ f j = u := by
        constructor
        · intro e
          by_contra h
          have p := mul_lt_mul_of_pos_left (Real.add_one_lt_exp (sub_ne_zero.mpr h)) (Real.exp_pos u)
          rw [← Real.exp_add, show u + (f j-u) = f j by ring] at p
          dsimp [g] at e
          linarith
        · intro e
          simp [g,e]
          ring
      have val : S T g = T.card * Real.exp u := by
        rw [show S T g = _ from affine T f _ _]
        have hu : u * T.card = S T f := div_mul_cancel₀ _ hn
        rw [← hu]
        ring
      change T.card * Real.exp u ≤ _ ∧ (T.card * Real.exp u = _ ↔ _)
      rw [← val]
      obtain ⟨hle,he⟩ := compare T g _ (fun j _ => tan j)
      refine ⟨hle, he.trans ?_⟩
      constructor
      · intro h
        exact ⟨u,fun j hj => (eqtan j).mp (h j hj)⟩
      · rintro ⟨c,hc⟩
        have hc' := (compare T f (fun _ => c) (fun j hj => (hc j hj).le)).2.mpr hc
        have hconst := affine T f 0 c
        simp only [zero_mul,zero_add] at hconst
        have hu : u = c := by
          dsimp [u]
          rw [hc',hconst]
          field_simp
        exact fun j hj => (eqtan j).mpr ((hc j hj).trans hu.symm)
    let P := batchClass Y (B : Multiset (Fin N)) y
    let Q := batchClassCompl Y (B : Multiset (Fin N)) y
    let p : ℝ := P.card - 1
    have hp : 0 < p := by
      have : (2:ℝ) ≤ P.card := by exact_mod_cast hB
      dsimp [p]
      linarith
    have splitB : (B : Multiset (Fin N)) = P + Q :=
      (Multiset.filter_add_not (fun j => Y j = y) _).symm
    let L := fun i => Real.log (p + Q.card * Real.exp (sInd Z Y B y i))
    let R := fun i => -(1/p * S (P.erase i) (fun j => scLogRatio Z B i j))
    have point (i) (hi : i ∈ P) :
        L i ≤ R i ∧ (L i = R i ↔
          (∃ c, ∀ j ∈ P.erase i, inner ℝ (Z i) (Z j) = c) ∧
          (∃ c, ∀ j ∈ Q, inner ℝ (Z i) (Z j) = c)) := by
      let f := fun j => inner ℝ (Z i) (Z j)
      let T := P.erase i
      have hc : (T.card : ℝ) = p := by
        dsimp [T,p]
        rw [Multiset.card_erase_of_mem hi, Nat.pred_eq_sub_one, Nat.cast_sub (by change 2 ≤ P.card at hB; omega : 1 ≤ P.card)]
        norm_num
      let u := S T f / p
      let v := S Q f / Q.card
      have si : sInd Z Y B y i = v-u := by
        change -(1/p) * S T f + (if P.card = b then 0 else 1/(Q.card:ℝ) * S Q f) = v-u
        split_ifs with e
        · have eq := congrArg Multiset.card splitB
          rw [Multiset.card_add, Sym.card_coe] at eq
          have : Q.card = 0 := by omega
          simp [v,this,u,div_eq_mul_inv]
          ring
        · dsimp [u,v]
          ring
      let E := fun j => Real.exp (f j)
      let d := S T E + S Q E
      have h1 := jensen T f
      have h2 := jensen Q f
      dsimp only at h1 h2
      rw [hc] at h1
      change p * Real.exp u ≤ S T E ∧ (_ ↔ _) at h1
      change Q.card * Real.exp v ≤ S Q E ∧ (_ ↔ _) at h2
      have q0 : 0 ≤ (Q.card:ℝ) := by positivity
      have dpos : 0 < d := add_pos_of_pos_of_nonneg
        (lt_of_lt_of_le (mul_pos hp (Real.exp_pos u)) h1.1)
        (le_trans (mul_nonneg q0 (Real.exp_pos v).le) h2.1)
      have denom : S ((B : Multiset (Fin N)).erase i) E = d := by
        rw [splitB, Multiset.erase_add_left_pos _ hi]
        simp [S,d,T]
      have rr : R i = Real.log d - u := by
        have ratio (j) : scLogRatio Z B i j = 1 * f j + (-Real.log d) := by
          change Real.log (Real.exp (f j) / S ((B : Multiset (Fin N)).erase i) E) = _
          rw [denom,Real.log_div (Real.exp_pos _).ne' dpos.ne',Real.log_exp]
          ring
        dsimp only [R]
        change -(1/p * S T _) = _
        simp_rw [ratio]
        rw [affine,hc]
        dsimp [u]
        field_simp
        <;> ring
      let a := p * Real.exp u + Q.card * Real.exp v
      have apos : 0 < a := add_pos_of_pos_of_nonneg (mul_pos hp (Real.exp_pos _))
        (mul_nonneg q0 (Real.exp_pos _).le)
      have ll : L i = Real.log a - u := by
        dsimp only [L]
        rw [si,Real.exp_sub]
        rw [← Real.log_exp u, ← Real.log_div apos.ne' (Real.exp_pos u).ne']
        congr 1
        dsimp [a]
        simp only [Real.log_exp]
        field_simp <;> ring
      rw [ll,rr,sub_le_sub_iff_right,sub_left_inj,Real.log_injOn_pos.eq_iff (Set.mem_Ioi.mpr apos) (Set.mem_Ioi.mpr dpos)] <;> try assumption
      all_goals first
        | exact ⟨Real.log_le_log apos (add_le_add h1.1 h2.1),by
            rw [← h1.2, ← h2.2]
            dsimp [a,d]
            constructor
            · intro e
              exact ⟨by linarith [h1.1,h2.1],by linarith [h1.1,h2.1]⟩
            · rintro ⟨e1,e2⟩
              rw [e1,e2]⟩
        | assumption
    have total := compare P L R (fun i hi => (point i hi).1)
    have sumR : scClassBatchLoss Z Y B y = S P R := by
      unfold scClassBatchLoss
      rw [if_pos (by omega)]
      have H := affine P (fun i => 1/p * S (P.erase i) (fun j => scLogRatio Z B i j)) (-1) 0
      simpa [S,R,p,P] using H.symm
    rw [sumR]
    change S P L ≤ S P R ∧ (S P R = S P L ↔ _)
    refine ⟨total.1, eq_comm.trans (total.2.trans ?_)⟩
    exact forall_congr' (fun i => forall_congr' (fun hi => (point i hi).2))
  let S (T : Multiset (Fin N)) (f : Fin N → ℝ) := (T.map f).sum
  have affine (T : Multiset (Fin N)) (f : Fin N → ℝ) (a c : ℝ) :
      S T (fun j => a * f j + c) = a * S T f + T.card * c := by
    induction T using Multiset.induction_on with
    | empty => simp [S]
    | cons x t ih =>
      simp only [S, Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add,
        Nat.cast_one] at ih ⊢
      rw [ih]
      ring
  have compare (T : Multiset (Fin N)) (f g : Fin N → ℝ) (H : ∀ j ∈ T, f j ≤ g j) :
      S T f ≤ S T g ∧ (S T f = S T g ↔ ∀ j ∈ T, f j = g j) := by
    induction T using Multiset.induction_on with
    | empty => simp [S]
    | cons x t ih =>
      have hx := H x (by simp)
      obtain ⟨ht, he⟩ := ih (fun j hj => H j (by simp [hj]))
      simp only [S, Multiset.map_cons, Multiset.sum_cons] at *
      refine ⟨add_le_add hx ht, ?_⟩
      rw [Multiset.forall_mem_cons, ← he]
      constructor
      · intro e
        exact ⟨by linarith, by linarith⟩
      · rintro ⟨a,b⟩
        rw [a,b]

  let P (y : Fin K) (B : Sym (Fin N) b) := batchClass Y (B : Multiset (Fin N)) y
  let Q (y : Fin K) (B : Sym (Fin N) b) := batchClassCompl Y (B : Multiset (Fin N)) y
  have cards y B : (P y B).card + (Q y B).card = b := by
    rw [← Multiset.card_add]
    change ((B : Multiset (Fin N)).filter _ + (B : Multiset (Fin N)).filter _).card = b
    rw [Multiset.filter_add_not, Sym.card_coe]
  have meanId y B (hp : 2 ≤ (P y B).card) :
      S (P y B) (sInd Z Y B y) = (P y B).card * sAux Z Y B y := by
    let T := P y B
    let U := Q y B
    let f := fun i => S (T.erase i) (fun j => inner ℝ (Z i) (Z j))
    let g := fun i => S U (fun j => inner ℝ (Z i) (Z j))
    have addS (V : Multiset (Fin N)) (u v : Fin N → ℝ) :
        S V (fun i => u i + v i) = S V u + S V v := by
      induction V using Multiset.induction_on with
      | empty => simp [S]
      | cons x t ih => simp only [S, Multiset.map_cons, Multiset.sum_cons] at *; linarith
    have scale (V : Multiset (Fin N)) (u : Fin N → ℝ) (a : ℝ) :
        S V (fun i => a * u i) = a * S V u := by simpa using affine V u a 0
    have ht : (T.card : ℝ) ≠ 0 := by exact_mod_cast (show T.card ≠ 0 by change 2 ≤ T.card at hp; omega)
    change S T (fun i => -(1/((T.card:ℝ)-1)) * f i +
      (if T.card = b then 0 else 1/(U.card:ℝ) * g i)) =
      T.card * (-(1/((T.card:ℝ)*(T.card-1))) * S T f +
        (if T.card = b then 0 else 1/((T.card:ℝ)*U.card) * S T g))
    by_cases hz : T.card = b
    · simp only [if_pos hz,add_zero,scale,mul_inv_rev,one_div]
      field_simp
      <;> ring
    · simp only [if_neg hz,addS,scale,one_div,mul_inv_rev]
      field_simp
      <;> ring
  let F (l : ℕ) (x : ℝ) := Real.log ((l:ℝ)-1+((b:ℝ)-l)*Real.exp x)
  let D (l : ℕ) (x : ℝ) := ((b:ℝ)-l)*Real.exp x / ((l:ℝ)-1+((b:ℝ)-l)*Real.exp x)
  have tangent l (hl : l ∈ Icc 2 b) (u x : ℝ) :
      D l u * (x-u) + F l u ≤ F l x ∧
      (D l u * (x-u) + F l u = F l x ↔ l = b ∨ x = u) := by
    by_cases he : l = b
    · simp [he,D,F]
    obtain ⟨hl₂,hlb⟩ := mem_Icc.mp hl
    let a := (l:ℝ)-1
    let c := (b:ℝ)-l
    have ha : 0 < a := by
      dsimp [a]
      have : (2:ℝ) ≤ l := by exact_mod_cast hl₂
      linarith
    have hc : 0 < c := sub_pos.mpr (by exact_mod_cast (lt_of_le_of_ne hlb he))
    have hpos (z : ℝ) : 0 < a+c*Real.exp z := by positivity
    have hd (z : ℝ) : HasDerivAt (F l) (D l z) z := by
      convert (((Real.hasDerivAt_exp z).const_mul c).const_add a).log (hpos z).ne' using 1 <;>
        simp [F,D,a,c,add_comm] <;> ring
    have mono : StrictMono (D l) := by
      intro v w hv
      change c*Real.exp v / _ < c*Real.exp w / _
      apply (div_lt_div_iff₀ (hpos v) (hpos w)).2
      nlinarith [mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hv) hc) ha]
    have mv (v w : ℝ) (h : v < w) := exists_hasDerivAt_eq_slope (F l) (D l) h
      (fun z _ => (hd z).continuousAt.continuousWithinAt) (fun z _ => hd z)
    rcases lt_trichotomy x u with h|h|h
    · obtain ⟨z,hz,e⟩ := mv x u h
      have p := mul_lt_mul_of_pos_right (mono hz.2) (sub_pos.mpr h)
      rw [eq_div_iff (sub_ne_zero.mpr h.ne')] at e
      have s : D l u * (x-u) + F l u < F l x := by linarith
      simp [s.le,s.ne,he,h.ne]
    · simp [h]
    · obtain ⟨z,hz,e⟩ := mv u x h
      have p := mul_lt_mul_of_pos_right (mono hz.1) (sub_pos.mpr h)
      rw [eq_div_iff (sub_ne_zero.mpr h.ne')] at e
      have s : D l u * (x-u) + F l u < F l x := by linarith
      simp [s.le,s.ne,he,h.ne']
  let C (y : Fin K) (B : Sym (Fin N) b) := scClassBatchLoss Z Y (B : Multiset (Fin N)) y
  let G (l : ℕ) (f : Fin K → Sym (Fin N) b → ℝ) := ∑ y, ∑ B ∈ batchesWithCount Y b y l, f y B
  have regroup : scLoss Z Y b = ∑ l ∈ Icc 2 b, G l C := by
    have batch (B : Sym (Fin N) b) : scBatchLoss Z Y (B : Multiset (Fin N)) = ∑ y, C y B := by
      let r (y : Fin K) (i : Fin N) := if 1 < (P y B).card then
        1 / ((P y B).card - 1 : ℝ) * S ((P y B).erase i) (fun j => scLogRatio Z B i j) else 0
      have partition (V : Multiset (Fin N)) :
          S V (fun i => r (Y i) i) = ∑ y, S (batchClass Y V y) (r y) := by
        induction V using Multiset.induction_on with
        | empty => simp [S,batchClass]
        | cons i t ih =>
          have step y : S (batchClass Y (i ::ₘ t) y) (r y) =
              (if Y i = y then r y i else 0) + S (batchClass Y t y) (r y) := by
            by_cases h : Y i = y <;> simp [S,batchClass,h]
          simp only [step,Finset.sum_add_distrib]
          simpa [S] using congrArg (r (Y i) i + ·) ih
      change -S _ (fun i => r (Y i) i) = _
      rw [partition, ← Finset.sum_neg_distrib]
      apply sum_congr rfl
      intro y _
      by_cases h : 1 < (P y B).card
      · simp [C,r,scClassBatchLoss,P,S] at h ⊢
        simp [h]
      · change ¬ 1 < (batchClass Y (B : Multiset (Fin N)) y).card at h
        simp [C,r,scClassBatchLoss,P,S,h]
    simp only [scLoss,batch,G,batchesWithCount,Finset.sum_filter]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    apply sum_congr rfl
    intro y _
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro B _
    by_cases h : 2 ≤ (P y B).card
    · have hm : (P y B).card ∈ Icc 2 b := mem_Icc.mpr ⟨h,by have := cards y B; omega⟩
      change C y B = ∑ x ∈ Icc 2 b, if (P y B).card = x then C y B else 0
      simp [hm]
    · have hz : C y B = 0 := if_neg (by change ¬ 1 < (P y B).card; omega)
      simp [hz]
  let M (l : ℕ) : ℝ := batchCountTotal Y b l
  let u (l : ℕ) := 1 / M l * G l (fun y B => sAux Z Y B y)
  let A (l : ℕ) (y : Fin K) (B : Sym (Fin N) b) :=
    (l:ℝ) * (D l (u l) * sAux Z Y B y + (F l (u l) - D l (u l) * u l))
  have linearG l (f : Fin K → Sym (Fin N) b → ℝ) (a c : ℝ) :
      G l (fun y B => a * f y B + c) = a * G l f + M l * c := by
    simp [G,M,batchCountTotal,Finset.sum_add_distrib,Finset.mul_sum,Finset.sum_mul]
  have mass l : G l (A l) = (l:ℝ) * M l * F l (u l) := by
    let f := fun (y : Fin K) (B : Sym (Fin N) b) => sAux Z Y B y
    have e := linearG l f ((l:ℝ)*D l (u l)) ((l:ℝ)*(F l (u l)-D l (u l)*u l))
    have eqA : A l = fun y B => ((l:ℝ)*D l (u l))*f y B + (l:ℝ)*(F l (u l)-D l (u l)*u l) := by
      funext y B; dsimp [A,f]; ring
    rw [eqA,e]
    by_cases h : M l = 0
    · have hnat : batchCountTotal Y b l = 0 := by simpa [M] using h
      have empty (y : Fin K) : batchesWithCount Y b y l = ∅ :=
        Finset.card_eq_zero.mp ((Finset.sum_eq_zero_iff.mp hnat) y (mem_univ _))
      have zero : G l f = 0 := by simp [G,empty]
      rw [zero,h]; ring
    · dsimp only [u,f]; field_simp; ring
  let Local (y : Fin K) (B : Sym (Fin N) b) := ∀ i ∈ P y B,
    (∃ c : ℝ, ∀ j ∈ (P y B).erase i, inner ℝ (Z i) (Z j) = c) ∧
    (∃ d : ℝ, ∀ j ∈ Q y B, inner ℝ (Z i) (Z j) = d)
  have point l (hl : l ∈ Icc 2 b) y B (hm : B ∈ batchesWithCount Y b y l) :
      A l y B ≤ C y B ∧ (A l y B = C y B ↔ Local y B ∧
        ∀ i ∈ P y B, l = b ∨ sInd Z Y B y i = u l) := by
    have hc : (P y B).card = l := (mem_filter.mp hm).2
    have hp : 2 ≤ (P y B).card := hc.symm ▸ (mem_Icc.mp hl).1
    have hq : ((Q y B).card : ℝ) = (b:ℝ)-l := by
      have h : l + (Q y B).card = b := hc ▸ cards y B
      exact sub_eq_of_eq_add' (by exact_mod_cast h.symm) |>.symm
    let f := sInd Z Y B y
    have J := innerBound y B hp
    change S (P y B) (fun i => Real.log (((P y B).card:ℝ)-1+(Q y B).card*Real.exp (f i))) ≤ C y B ∧ (_ ↔ Local y B) at J
    change _ ∧ (C y B = S (P y B) (fun i => Real.log (((P y B).card:ℝ)-1+(Q y B).card*Real.exp (f i))) ↔ _) at J
    rw [hc,hq] at J
    let k := D l (u l)
    let d := F l (u l) - k*u l
    have t (i) : k*f i+d ≤ F l (f i) ∧ (k*f i+d = F l (f i) ↔ l=b ∨ f i=u l) := by
      convert tangent l hl (u l) (f i) using 2 <;> dsimp [k,d] <;> ring
    have cmp := compare (P y B) (fun i => k*f i+d) (fun i => F l (f i)) (fun i _ => (t i).1)
    have aff := affine (P y B) f k d
    have e : S (P y B) (fun i => k*f i+d) = A l y B := by
      rw [aff,show S (P y B) f = _ from meanId y B hp,hc]
      dsimp [A,k,d]; ring
    rw [e] at cmp
    refine ⟨cmp.1.trans J.1, ?_⟩
    constructor
    · intro H
      have e₁ := le_antisymm cmp.1 (H ▸ J.1)
      have e₂ := le_antisymm J.1 (H ▸ cmp.1)
      exact ⟨J.2.mp e₂.symm,fun i hi => (t i).2.mp (cmp.2.mp e₁ i hi)⟩
    · rintro ⟨H,V⟩
      exact (cmp.2.mpr fun i hi => (t i).2.mpr (V i hi)).trans (J.2.mpr H).symm
  let crit := ∀ l ∈ Icc 2 b, ∀ y B, B ∈ batchesWithCount Y b y l →
    Local y B ∧ ∀ i ∈ P y B, l = b ∨ sInd Z Y B y i = u l
  have leB l (hl : l ∈ Icc 2 b) y := fun B hm => (point l hl y B hm).1
  have ley l (hl : l ∈ Icc 2 b) y := sum_le_sum (leB l hl y)
  have lel l (hl : l ∈ Icc 2 b) : G l (A l) ≤ G l C := sum_le_sum (fun y _ => ley l hl y)
  have characterization :
      (∑ l ∈ Icc 2 b, G l (A l)) = (∑ l ∈ Icc 2 b, G l C) ↔ crit := by
    rw [sum_eq_sum_iff_of_le lel]
    apply forall_congr' ; intro l
    apply forall_congr' ; intro hl
    unfold G
    rw [sum_eq_sum_iff_of_le (fun y _ => ley l hl y)]
    simp only [mem_univ,true_implies]
    apply forall_congr' ; intro y
    rw [sum_eq_sum_iff_of_le (leB l hl y)]
    exact forall_congr' fun B => forall_congr' fun hm => (point l hl y B hm).2
  have constS (V : Multiset (Fin N)) (f : Fin N → ℝ) (c : ℝ) (H : ∀ i ∈ V, f i = c) :
      S V f = V.card*c := by
    change (V.map f).sum = _
    rw [Multiset.map_congr rfl (g := fun _ => c) H]
    simp
  have valInd y B i (hi : i ∈ P y B) (hp : 2 ≤ (P y B).card) (hm : (P y B).card < b)
      (a d : ℝ) (ha : ∀ j ∈ (P y B).erase i, inner ℝ (Z i) (Z j) = a)
      (hd : ∀ j ∈ Q y B, inner ℝ (Z i) (Z j) = d) : sInd Z Y B y i = d-a := by
    have ht : ((P y B).card:ℝ)-1 ≠ 0 := by
      have : (2:ℝ) ≤ (P y B).card := by exact_mod_cast hp
      linarith
    have hq : ((Q y B).card:ℝ) ≠ 0 := by
      have := cards y B
      exact_mod_cast (show (Q y B).card ≠ 0 by omega)
    have ec : (((P y B).erase i).card:ℝ) = (P y B).card-1 := by
      rw [Multiset.card_erase_of_mem hi,Nat.pred_eq_sub_one,Nat.cast_sub (by omega : 1 ≤ (P y B).card)]
      norm_num
    change -(1/((P y B).card-1:ℝ))* S ((P y B).erase i) _ +
      (if (P y B).card = b then 0 else (1/((Q y B).card:ℝ))* S (Q y B) _) = _
    rw [if_neg hm.ne,constS _ _ a ha,constS _ _ d hd,ec]
    field_simp
    <;> ring
  change (∑ l ∈ Icc 2 b, (l:ℝ)*M l*F l (u l)) ≤ _ ∧ (_ = (∑ l ∈ Icc 2 b, (l:ℝ)*M l*F l (u l)) ↔ _)
  simp_rw [← mass]
  rw [regroup]
  refine ⟨sum_le_sum lel,eq_comm.trans (characterization.trans ?_)⟩
  constructor
  · intro H
    have self (n : Fin N) : inner ℝ (Z n) (Z n) = ρ^2 := by rw [real_inner_self_eq_norm_sq,hZ]
    have same (n m : Fin N) (hnm : Y n = Y m) : inner ℝ (Z n) (Z m) = ρ^2 := by
      let R := Multiset.replicate (b-3) n
      let B : Sym (Fin N) b := ⟨n ::ₘ n ::ₘ m ::ₘ R,by simp [R]; omega⟩
      have p : P (Y n) B = n ::ₘ n ::ₘ m ::ₘ R := by
        change Multiset.filter _ (n ::ₘ n ::ₘ m ::ₘ R) = _
        simp [R,hnm,Multiset.mem_replicate]
      have hc : (P (Y n) B).card = b := by rw [p]; simp [R]; omega
      have hm : B ∈ batchesWithCount Y b (Y n) b := mem_filter.mpr ⟨mem_univ _,hc⟩
      obtain ⟨c,hc'⟩ := ((H b (mem_Icc.mpr ⟨by omega,le_rfl⟩) (Y n) B hm).1 n (by simp [p])).1
      rw [p,Multiset.erase_cons_head] at hc'
      exact (hc' m (by simp)).trans ((hc' n (by simp)).symm.trans (self n))
    refine ⟨⟨ρ^2,same⟩, ⟨u (b-1)+ρ^2,?_⟩⟩
    intro n m hnm
    let R := Multiset.replicate (b-2) n
    let B : Sym (Fin N) b := ⟨n ::ₘ m ::ₘ R,by simp [R]; omega⟩
    have p : P (Y n) B = n ::ₘ R := by
      change Multiset.filter _ (n ::ₘ m ::ₘ R) = _
      simp [R,hnm.symm,Multiset.mem_replicate]
    have q : Q (Y n) B = {m} := by
      change Multiset.filter _ (n ::ₘ m ::ₘ R) = _
      have er : R.filter (fun j => Y j ≠ Y n) = 0 := Multiset.filter_eq_nil.mpr (fun j hj => by rw [Multiset.eq_of_mem_replicate hj]; simp)
      simp [hnm.symm,er]
    have hc : (P (Y n) B).card = b-1 := by rw [p]; simp [R]; omega
    have hm : B ∈ batchesWithCount Y b (Y n) (b-1) := mem_filter.mpr ⟨mem_univ _,hc⟩
    have hi : n ∈ P (Y n) B := by simp [p]
    have e := (H (b-1) (mem_Icc.mpr ⟨by omega,by omega⟩) (Y n) B hm).2 n hi
    have v := valInd (Y n) B n hi (by omega) (by omega) (ρ^2) (inner ℝ (Z n) (Z m))
      (by intro j hj; rw [p,Multiset.erase_cons_head] at hj; have hh := (Multiset.mem_replicate.mp hj).2; subst j; exact self n)
      (by intro j hj; simpa [q] using congrArg (fun k => inner ℝ (Z n) (Z k)) (Multiset.mem_singleton.mp (q ▸ hj)))
    linarith [e.resolve_left (by omega)]
  · rintro ⟨⟨a,ha⟩,⟨d,hd⟩⟩
    have loc y B i (hi : i ∈ P y B) :
        (∀ j ∈ (P y B).erase i, inner ℝ (Z i) (Z j) = a) ∧
        (∀ j ∈ Q y B, inner ℝ (Z i) (Z j) = d) := by
      have ei : Y i = y := (Multiset.mem_filter.mp hi).2
      exact ⟨fun j hj => ha _ _ (ei.trans (Multiset.mem_filter.mp (Multiset.mem_of_mem_erase hj)).2.symm),
        fun j hj => hd _ _ (by rw [ei]; exact Ne.symm (Multiset.mem_filter.mp hj).2)⟩
    intro l hl y B hm
    refine ⟨fun i hi => ⟨⟨a,(loc y B i hi).1⟩,⟨d,(loc y B i hi).2⟩⟩,?_⟩
    by_cases he : l = b
    · exact fun _ _ => Or.inl he
    have h₂ := (mem_Icc.mp hl).1
    have hlt := lt_of_le_of_ne (mem_Icc.mp hl).2 he
    have vi y' B' (hm' : B' ∈ batchesWithCount Y b y' l) i' (hi' : i' ∈ P y' B') :
        sInd Z Y B' y' i' = d-a := by
      have hc : (P y' B').card = l := (mem_filter.mp hm').2
      exact valInd y' B' i' hi' (by omega) (by omega) a d (loc _ _ _ hi').1 (loc _ _ _ hi').2
    have aux y' B' (hm' : B' ∈ batchesWithCount Y b y' l) : sAux Z Y B' y' = d-a := by
      have hc : (P y' B').card = l := (mem_filter.mp hm').2
      have eq := meanId y' B' (by omega)
      rw [constS _ _ _ (vi _ _ hm'),hc] at eq
      exact mul_left_cancel₀ (by exact_mod_cast (show l ≠ 0 by omega)) eq.symm
    have sum : G l (fun y' B' => sAux Z Y B' y') = M l * (d-a) := by
      calc
        _ = G l (fun _ _ => d-a) := sum_congr rfl fun y' _ => sum_congr rfl (aux y')
        _ = _ := by simpa using linearG l (fun _ _ => 0) 0 (d-a)
    have pos : 0 < M l := by
      change 0 < (↑(∑ y', (batchesWithCount Y b y' l).card) : ℝ)
      exact_mod_cast lt_of_lt_of_le (Finset.card_pos.mpr ⟨B,hm⟩)
        (Finset.single_le_sum (fun y' _ => Nat.zero_le (batchesWithCount Y b y' l).card) (mem_univ y))
    have eu : u l = d-a := by dsimp only [u]; rw [sum]; field_simp
    exact fun i hi => Or.inr ((vi y B hm i hi).trans eu.symm)

end SupConGeometry
