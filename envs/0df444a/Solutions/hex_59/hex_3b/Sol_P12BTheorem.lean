-- Prove2me | solution 1 for P12BTheorem
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-16T00:22:03.241052+00:00
-- url     : https://prove2.me/submissions/743f48b8-587f-45d1-8bd2-6c7a5c240dce

module
public import Definitions.hex_b4.hex_bf.Def_P12BResult
@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
noncomputable section
namespace Polar
open Finset Module Classical
variable {V W : Type} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
private theorem parity (x : F) : x+x = 0 := (show ∀ a : ZMod 2, a+a=0 by decide) _
private theorem sym {B : Form V} (h : Alt B) (x y) : B x y = B y x := by
  have eq := h (x+y)
  simp only [map_add,LinearMap.add_apply,h x,h y,zero_add,add_zero] at eq
  exact add_left_cancel (eq.trans (parity (B y x)).symm)
private theorem extendIso {B : Form V} (alt : Alt B) {L : Submodule F V} (l : Iso B L)
    {x : V} (ok : ∀ w ∈ L, B w x=0) : Iso B (L ⊔ Submodule.span F {x}) := by
  intro u hu v hv
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hu
  obtain ⟨c,hc,d,hd,rfl⟩ := Submodule.mem_sup.mp hv
  obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hb
  obtain ⟨s,rfl⟩ := Submodule.mem_span_singleton.mp hd
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,l a ha c hc,ok a ha,
    sym alt x c,ok c hc,alt x,smul_zero,zero_add]
namespace System
variable (Q : System V W) [Module.Finite F W]
private theorem maximal [Module.Finite F V] (t : Q.Tags) : ∃ L, Q.Adapted t L := by
  have grow : ∀ h (L : Submodule F V), finrank F Q.T ≤ finrank F L+h → L≤Q.T → Iso (Q.form t) L →
      ∃ H, Q.Adapted t H := by
    intro h;induction h with
    | zero =>
      intro L rank s l
      have eq := Submodule.eq_of_le_of_finrank_eq s (le_antisymm (Submodule.finrank_mono s) rank)
      exact ⟨L,s,l,fun x hx _ => eq.symm ▸ hx⟩
    | succ h ih =>
      intro L rank s l
      by_cases m : ∀ x ∈ Q.T, (∀ w ∈ L, Q.form t w x=0) → x∈L
      · exact ⟨L,s,l,m⟩
      · push Not at m;obtain ⟨x,hx,p,no⟩ := m
        apply ih (L ⊔ Submodule.span F {x})
        · rw [Submodule.finrank_sup_span_singleton no];omega
        · exact sup_le s (Submodule.span_le.mpr (by rintro _ rfl;exact hx))
        · exact extendIso (fun v => by simp [form,Q.alt]) l p
  exact grow (finrank F Q.T) ⊥ (by simp) bot_le (by simp [Iso])

private theorem retraction (x : Q.P) : Q.retract x.val = x :=
  DFunLike.congr_fun (Classical.choose_spec (LinearMap.exists_extend (LinearMap.id : Q.P →ₗ[F] Q.P))) x
private theorem signAdd (a b : F) : sign (a+b) = sign a * sign b := by
  have h : ∀ a b : ZMod 2, sign (a+b) = sign a * sign b := by decide
  exact h a b
private theorem signNZ (x : F) (h : x≠0) : sign x = -1 := if_neg h
private theorem orth (x : W) (hx : x∈Q.P) :
    (∑ t : Q.Tags, sign (Q.character t x)) = if x=0 then (2:ℤ)^Q.d else 0 := by
  by_cases z : x=0
  · subst x;simp [sign,Tags,F,ZMod.card]
  rw [if_neg z]
  have nx : Q.retract x ≠ 0 := by
    have e := Q.retraction ⟨x,hx⟩;dsimp only at e;rw [e];exact fun v => z (congrArg Subtype.val v)
  obtain ⟨f,hf⟩ : ∃ f : Dual F Q.P, f (Q.retract x) ≠ 0 := by
    by_contra! k;exact nx ((Module.forall_dual_apply_eq_zero_iff F _).mp k)
  obtain ⟨u,rfl⟩ := ((finBasis F Q.P).constr F (M':=F)).surjective f
  have k : Q.character u x ≠ 0 := hf
  let a := fun t : Q.Tags => sign (Q.character t x)
  have cancel : ∑ t, a t = ∑ t, -a t := by
    apply Fintype.sum_equiv (Equiv.addRight (-u))
    intro t;change a t = -a (t + -u)
    have e : t=(t + -u)+u := by simp
    unfold a;conv_lhs => rw [e]
    have d : Q.character (t + -u + u) x = Q.character (t + -u) x + Q.character u x := by
      unfold character;rw [map_add];rfl
    rw [d,signAdd,signNZ _ k,mul_neg_one];
  rw [sum_neg_distrib] at cancel
  change ∑ t, a t = 0;omega
private def piece (t : Q.Tags) (x : V) : ℤ := if Q.q x ∈ Q.P then sign (Q.character t (Q.q x)) else 0

private theorem cross (t : Q.Tags) (x w : V) :
    Q.character t (Q.q (w+x)) = Q.character t (Q.q x) +
      (Q.character t (Q.q w - Q.q 0) + Q.form t w x) := by
  rw [Q.add];simp only [form,LinearMap.compr₂_apply,map_add,map_sub];abel
private theorem slice (x w : V) (h : w ∈ Q.T) : Q.q (w+x) ∈ Q.P ↔ Q.q x ∈ Q.P := by
  have e : Q.P.mkQ (Q.q w - Q.q 0)=0 := h
  have z : Q.P.mkQ (Q.B w x) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span ⟨(w,x),rfl⟩)
  have eq : Q.P.mkQ (Q.q (w+x)) = Q.P.mkQ (Q.q x) := by
    rw [Q.add,show Q.q w+Q.q x-Q.q 0+Q.B w x = Q.q w-Q.q 0 + Q.q x + Q.B w x by abel]
    rw [map_add,map_add,e,z,zero_add,add_zero]
  exact ((Submodule.Quotient.mk_eq_zero Q.P).symm.trans ((congrArg (· = 0) eq).to_iff)).trans
    (Submodule.Quotient.mk_eq_zero _)
private theorem oneCoset (t : Q.Tags) (L : Submodule F V) (ad : Q.Adapted t L) (x : V) (hx : Q.Good t L x) :
    ∀ y, Q.Good t L y ↔ y-x ∈ L := by
  intro y;constructor
  · intro h
    apply ad.2.2
    · rw [T,LinearMap.mem_ker,map_sub,sub_eq_zero]
      change Q.P.mkQ (Q.q y-Q.q 0) = Q.P.mkQ (Q.q x-Q.q 0)
      have a : Q.P.mkQ (Q.q y) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr h.1
      have b : Q.P.mkQ (Q.q x) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hx.1
      rw [map_sub,map_sub,a,b]
    · intro w hw;rw [map_sub,sub_eq_zero];exact add_left_cancel ((h.2 w hw).trans (hx.2 w hw).symm)
  · intro h;have e : y = (y-x)+x := (sub_add_cancel _ _).symm
    rw [e];refine ⟨(Q.slice x _ (ad.1 h)).mpr hx.1,?_⟩
    intro w hw;rw [map_add,ad.2.1 w hw _ h,zero_add];exact hx.2 w hw
private theorem cancelInside [Fintype V] (t : Q.Tags) (L : Submodule F V) (ad : Q.Adapted t L) :
    (∑ x, Q.piece t x) = ∑ x, if Q.Good t L x then Q.piece t x else 0 := by
  haveI : Fintype L := Fintype.ofFinite _
  let M : ℤ := Fintype.card L
  have nonzero : M ≠ 0 := Int.ofNat_ne_zero.mpr Fintype.card_ne_zero
  have inner (x : V) : (∑ w : L, Q.piece t (w.val+x)) = M * (if Q.Good t L x then Q.piece t x else 0) := by
    by_cases a : Q.q x ∈ Q.P
    · by_cases g : Q.Good t L x
      · rw [if_pos g]
        have same (w : L) : Q.piece t (w.val+x) = Q.piece t x := by
          unfold piece;rw [if_pos ((Q.slice x _ (ad.1 w.property)).mpr a),if_pos a,Q.cross,g.2 _ w.property,add_zero]
        simp [same,M]
      · rw [if_neg g,mul_zero];unfold Good at g;push Not at g
        obtain ⟨u,hu,ne⟩ := g a
        let v : L := ⟨u,hu⟩
        let J := fun w : L => Q.piece t (w.val+x)
        have flip (w : L) : J (w+v) = -J w := by
          change Q.piece t (w.val+u+x) = -Q.piece t (w.val+x)
          rw [add_comm w.val u,add_assoc];unfold piece
          rw [if_pos ((Q.slice _ _ (ad.1 hu)).mpr ((Q.slice x _ (ad.1 w.property)).mpr a)),
              if_pos ((Q.slice x _ (ad.1 w.property)).mpr a),Q.cross t _ u,map_add (Q.form t u),
              ad.2.1 _ hu _ w.property,zero_add,signAdd,signNZ _ ne,mul_neg_one]
        have z : (∑ w, J w) = ∑ w, -J w := by
          rw [←Equiv.sum_comp (Equiv.addRight v) J];exact sum_congr rfl (fun w _ => flip w)
        rw [sum_neg_distrib] at z;change ∑ w, J w=0;omega
    · rw [if_neg (fun h => a h.1),mul_zero]
      exact sum_eq_zero (fun w _ => if_neg (fun h => a ((Q.slice _ _ (ad.1 w.property)).mp h)))
  apply mul_left_cancel₀ nonzero
  calc
    _ = ∑ _w : L, ∑ x, Q.piece t x := by simp [M]
    _ = ∑ w : L, ∑ x, Q.piece t (w.val+x) := by
      apply sum_congr rfl;intro w _;exact (Equiv.sum_comp (Equiv.addLeft w.val) _).symm
    _ = _ := by rw [sum_comm];simp_rw [inner];rw [mul_sum]
private theorem gauss [Fintype V] (t : Q.Tags) (L : Submodule F V) (ad : Q.Adapted t L) :
    Q.solve t L = ∑ x, Q.piece t x := by
  rw [Q.cancelInside t L ad];unfold solve;split
  · next h =>
      let x := h.choose
      have g := h.choose_spec
      haveI : Fintype L := Fintype.ofFinite _
      rw [←sum_filter]
      have count : Fintype.card L = 2^finrank F L := by rw [Module.card_eq_pow_finrank (K:=F),ZMod.card]
      calc
        _ = ∑ _w : L, sign (Q.character t (Q.q x)) := by simp [count,x]
        _ = _ := by
          refine sum_bij (fun w _ => w.val+x) ?_ ?_ ?_ ?_
          · intro w _;refine mem_filter.mpr ⟨mem_univ _,(Q.oneCoset t L ad x g _).mpr ?_⟩;simpa using w.property
          · intro a _ b _ e;exact Subtype.ext (add_right_cancel e)
          · intro y hy;exact ⟨⟨y-x,(Q.oneCoset t L ad x g y).mp (mem_filter.mp hy).2⟩,mem_univ _,sub_add_cancel _ _⟩
          · intro w _;unfold piece
            rw [if_pos ((Q.slice x _ (ad.1 w.property)).mpr g.1),Q.cross,g.2 _ w.property,add_zero]
  · next no => push Not at no;simp [no]
private theorem counting : Counting := by
  intro V W _ _ _ _ _ _ Q
  refine ⟨by simp [Tags,F,ZMod.card],Q.maximal,?_⟩
  intro L ok
  simp_rw [fun t => Q.gauss t _ (ok t)];rw [sum_comm]
  have every (x : V) : (∑ t, Q.piece t x) = if Q.q x=0 then (2:ℤ)^Q.d else 0 := by
    by_cases h : Q.q x ∈ Q.P
    · simp only [piece,if_pos h];exact Q.orth _ h
    · have nz : Q.q x≠0 := fun e => h (by rw [e];exact Submodule.zero_mem _)
      simp [piece,h,nz]
  simp_rw [every];rw [←sum_filter,sum_const,solutions,Nat.card_eq_fintype_card,Fintype.card_subtype,nsmul_eq_mul,mul_comm]
end System
namespace Region
variable {I R Y Z : Type} [Fintype I] [Fintype V] [AddCommGroup R] [Module F R] [Fintype R]
  [AddCommGroup Y] [Module F Y] [AddCommGroup Z] [Module F Z] [Module.Finite F Z]
private theorem total (S : System V Z) (ok : ∀ t, ∃ L, S.Adapted t L) :
    algorithm S ok = S.solutions := by
  unfold algorithm;split
  · rw [System.solutions,Nat.card_eq_fintype_card,Fintype.card_subtype]
  · have h := (System.counting V Z S).2.2 (fun t => (ok t).choose) (fun t => (ok t).choose_spec)
    rw [h,show (2:ℤ)^S.d * S.solutions = ↑((2:ℕ)^S.d * S.solutions) by simp,Int.toNat_natCast]
    exact Nat.mul_div_cancel_left _ (by positivity)
private theorem jobs (S : System V Z) : work S = 2^min (finrank F V) S.d := by
  unfold work;split
  · next h => rw [min_eq_left h, Module.card_eq_pow_finrank (K:=F),ZMod.card]
  · next h => rw [min_eq_right (le_of_not_ge h)];exact (System.counting V Z S).1
private theorem checks (M : I → Y →ₗ[F] Z) (b : I → Z) :
    disjoint M b ↔ ∀ i j, i≠j → ∀ y, M i y=b i → M j y=b j → False := by
  constructor
  · intro h i j ne y l r;exact h _ _ ne ⟨y,Prod.ext l r⟩
  · rintro h i j ne ⟨y,e⟩;exact h _ _ ne y (congrArg Prod.fst e) (congrArg Prod.snd e)
private theorem fiber (L : R →ₗ[F] Z) (z : Z) :
    (∑ r, if L r=z then 1 else (0:ℕ)) =
    2^(finrank F R-finrank F L.range) * (if z∈L.range then 1 else 0) := by
  rw [←sum_filter,←card_eq_sum_ones];split
  · next h =>
      obtain ⟨x,rfl⟩ := h
      let E : {y // L y=L x} ≃ L.ker := {
        toFun := fun z => ⟨z.val-x,by rw [LinearMap.mem_ker,map_sub,z.property,sub_self]⟩
        invFun := fun y => ⟨y.val+x,by rw [map_add,LinearMap.mem_ker.mp y.property,zero_add]⟩
        left_inv := by intro z;apply Subtype.ext;exact sub_add_cancel _ _
        right_inv := by intro y;apply Subtype.ext;exact add_sub_cancel_right _ _ }
      have rank := L.finrank_range_add_finrank_ker
      rw [mul_one,←Fintype.card_subtype,←Nat.card_eq_fintype_card,Nat.card_congr E,
        Module.natCard_eq_pow_finrank (K:=F),Nat.card_eq_fintype_card,ZMod.card,
        show finrank F R-finrank F L.range = finrank F L.ker by omega]
  · next h =>
      have z' : (univ.filter fun r => L r=z) = ∅ := eq_empty_of_forall_notMem (fun r e => h ⟨r,(mem_filter.mp e).2⟩)
      rw [z',card_empty,mul_zero]
private theorem area (Q : System V Y) (A : R →ₗ[F] Y) (M : Y →ₗ[F] Z) (b : Z) :
    (∑ x : V × R, if M (Q.q x.1 + A x.2) = b then 1 else (0:ℕ)) =
    2^(finrank F R - finrank F (M.comp A).range) * (quotient Q A M b).solutions := by
  let L := M.comp A
  let S := quotient Q A M b
  have good (x) : b - M (Q.q x) ∈ L.range ↔ S.q x = 0 := by
    change _ ↔ L.range.mkQ (M (Q.q x) - b) = 0
    rw [show M (Q.q x)-b = -(b-M (Q.q x)) by abel, map_neg, neg_eq_zero]
    exact (Submodule.Quotient.mk_eq_zero _).symm
  have pair (x) (r) : M (Q.q x + A r)=b ↔ L r=b - M (Q.q x) := by
    rw [map_add,eq_sub_iff_add_eq',LinearMap.comp_apply]
  have n : S.solutions = ∑ x, if S.q x=0 then 1 else (0:ℕ) := by
    rw [System.solutions,Nat.card_eq_fintype_card,Fintype.card_subtype];simp
  rw [Fintype.sum_prod_type,n,mul_sum]
  apply sum_congr rfl;intro x _;rw [←good,←fiber L]
  apply sum_congr rfl;intro r _;simp only [pair]
private theorem complete : Complete := by
  intro I V R Y Z _ _ _ _ _ _ _ _ _ _ _ _ Q A M b
  refine ⟨checks M b,fun i => (System.counting V _ (quotient Q A (M i) (b i))).2.1,?_,
    sum_congr rfl (fun i _ => jobs _)⟩
  intro dis ok
  have one (y : Y) : (if ∃ i, M i y=b i then 1 else (0:ℕ)) =
      ∑ i, if M i y=b i then 1 else 0 := by
    split
    · next h =>
        obtain ⟨i,e⟩ := h
        rw [sum_eq_single_of_mem i (mem_univ _) (fun j _ ne => if_neg (fun f => (checks M b).mp dis j i ne y f e)),if_pos e]
    · next h => exact (sum_eq_zero (fun i _ => if_neg (fun e => h ⟨i,e⟩))).symm
  rw [accepts,Nat.card_eq_fintype_card,Fintype.card_subtype,card_eq_sum_ones, sum_filter]
  simp_rw [one];rw [sum_comm];apply sum_congr rfl;intro i _;rw [total,area]
end Region
end Polar
end

theorem solution : Polar.Region.Complete := by
  exact Polar.Region.complete
