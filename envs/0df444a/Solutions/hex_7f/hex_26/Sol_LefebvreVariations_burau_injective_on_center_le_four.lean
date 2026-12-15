-- Prove2me | solution 1 for LefebvreVariations.burau_injective_on_center_le_four
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-12-15T22:06:09.479542+00:00
-- url     : https://prove2.me/submissions/f1bfc8b1-dbeb-4a1b-82e7-46ba3f0874ad

import Mathlib
import Definitions.hex_f4.hex_8b.Def_BurauFaithful_UnreducedBurau

set_option autoImplicit false

/- Exponent sum and determinant through exp_zero from patunz, Prove2Me
   efa8dfc5-df03-49b2-8020-906ffcec3fed. Braid and Burau definitions by LG. -/
section
set_option autoImplicit false

open BraidsLinksMCG BurauFaithful LaurentPolynomial Matrix

namespace BurauAux

/-- The exponent sum `B_n → ℤ`. -/
noncomputable def expHom (n : ℕ) : ArtinBraidGroup n →* Multiplicative ℤ :=
  PresentedGroup.toGroup (f := fun _ : Fin (n - 1) => Multiplicative.ofAdd (1 : ℤ)) (by
    intro r hr
    simp only [braidRels, Set.mem_union] at hr
    rcases hr with ⟨i, j, h, rfl⟩ | ⟨i, j, h, rfl⟩
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
      group
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
      group)

theorem expHom_sigma (n : ℕ) (i : Fin (n - 1)) :
    expHom n (sigma i) = Multiplicative.ofAdd (1 : ℤ) :=
  PresentedGroup.toGroup.of _

/-- The determinant of a Burau generator. -/
theorem det_burauMatrix {n : ℕ} (i : Fin (n - 1)) :
    (burauMatrix i : Matrix (Fin n) (Fin n) (LaurentPolynomial ℤ)).det = -T 1 := by
  unfold burauMatrix burauQ
  rw [vecMulVec_eq (Fin 1), det_one_add_replicateCol_mul_replicateRow, dot_burau_self]
  ring

/-- Evaluation at `t = 2`. -/
noncomputable def ev : LaurentPolynomial ℤ →+* ℚ :=
  LaurentPolynomial.eval₂ (Int.castRingHom ℚ) (Units.mk0 (2 : ℚ) two_ne_zero)

theorem ev_T_one : ev (T 1) = 2 := by
  simp [ev]

/-- The determinant of the Burau representation, evaluated at `t = 2`. -/
noncomputable def D (n : ℕ) : ArtinBraidGroup n →* ℚˣ :=
  ((Units.map ev.toMonoidHom).comp Matrix.GeneralLinearGroup.det).comp (burauRep n)

theorem D_sigma (n : ℕ) (i : Fin (n - 1)) : ((D n (sigma i) : ℚˣ) : ℚ) = -2 := by
  have h1 : burauRep n (sigma i) = burauGen i := PresentedGroup.toGroup.of _
  show ev ((burauRep n (sigma i) : GL (Fin n) (LaurentPolynomial ℤ)) :
    Matrix (Fin n) (Fin n) (LaurentPolynomial ℤ)).det = -2
  rw [h1]
  show ev (burauMatrix i : Matrix (Fin n) (Fin n) (LaurentPolynomial ℤ)).det = -2
  rw [det_burauMatrix, map_neg, ev_T_one]

/-- The unit `-2`. -/
noncomputable def u : ℚˣ := Units.mk0 (-2 : ℚ) (by norm_num)

theorem D_eq (n : ℕ) : D n = (zpowersHom ℚˣ u).comp (expHom n) := by
  refine PresentedGroup.ext fun i => ?_
  apply Units.ext
  show ((D n (sigma i) : ℚˣ) : ℚ) = ((zpowersHom ℚˣ u (expHom n (sigma i)) : ℚˣ) : ℚ)
  rw [D_sigma, expHom_sigma]
  simp [u]

theorem neg_two_pow_ne_one (m : ℕ) (hm : m ≠ 0) : (-2 : ℚ) ^ m ≠ 1 := by
  intro h
  have h1 : |(-2 : ℚ) ^ m| = 1 := by rw [h, abs_one]
  rw [abs_pow] at h1
  have h2 : |(-2 : ℚ)| = 2 := by norm_num
  rw [h2] at h1
  have h3 : (1 : ℚ) < 2 ^ m := one_lt_pow₀ (by norm_num) hm
  linarith

theorem neg_two_zpow (k : ℤ) (h : (-2 : ℚ) ^ k = 1) : k = 0 := by
  rcases k with m | m
  · rw [Int.ofNat_eq_natCast, zpow_natCast] at h
    by_contra hne
    exact neg_two_pow_ne_one m (by simpa using hne) h
  · rw [zpow_negSucc, inv_eq_one] at h
    exact absurd h (neg_two_pow_ne_one (m + 1) (Nat.succ_ne_zero m))

/-- A braid in the kernel of the Burau representation has exponent sum zero. -/
theorem exp_zero (n : ℕ) (x : ArtinBraidGroup n) (hx : burauRep n x = 1) :
    Multiplicative.toAdd (expHom n x) = 0 := by
  have h1 : D n x = 1 := by
    simp [D, hx]
  rw [D_eq] at h1
  have h2 := congrArg (fun v : ℚˣ => (v : ℚ)) h1
  simp [u] at h2
  exact neg_two_zpow _ h2

end BurauAux

/- Model of the three-strand braid quotient from our solutions
   8a0d447f-745b-43fa-8ffe-515b7790a154 and be56350c-e45b-4e31-8a8e-564b3517044d.
   Positive words as in kaiyue's 8372c8bc-c594-4ebf-b6b5-d42ba21d6b35. -/
open Matrix BraidsLinksMCG
noncomputable section
namespace BQ
open ModularGroup

abbrev MatGroup := Matrix.SpecialLinearGroup (Fin 2) ℤ
abbrev G3 := ArtinBraidGroup 3
abbrev p : G3 := sigma (n:=3) ⟨0,by decide⟩
abbrev q : G3 := sigma (n:=3) ⟨1,by decide⟩
abbrev H := Subgroup.normalClosure ({(p*q)^6} : Set G3)
abbrev Q := G3 ⧸ H
def proj : G3 →* Q := QuotientGroup.mk' H
def rQ : Q := proj (p*q)
def sQ : Q := proj (p*q*p)

theorem rel3 : p*q*p = q*p*q := by
  let a := FreeGroup.of (⟨0,by decide⟩ : Fin (3-1))
  let b := FreeGroup.of (⟨1,by decide⟩ : Fin (3-1))
  have h : a*b*a*(b*a*b)⁻¹ ∈ braidRels 3 :=
    Or.inr ⟨⟨0,by decide⟩,⟨1,by decide⟩,rfl,rfl⟩
  have hv := PresentedGroup.one_of_mem h
  rw [map_mul,map_inv,mul_inv_eq_one,map_mul,map_mul,map_mul,map_mul] at hv
  exact hv

theorem sq_cube : sQ ^ 2 = rQ ^ 3 := by
  unfold sQ rQ
  rw [← map_pow,← map_pow,pow_two, show (p*q*p)*(p*q*p) = (p*q*p)*(q*p*q)
        from congrArg (fun z => p*q*p*z) rel3]
  simp only [pow_succ,pow_zero,one_mul,mul_assoc]

theorem four : sQ ^ 4 = 1 := by
  have hr : rQ ^ 6 = 1 := by
    unfold rQ
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (Set.mem_singleton _))
  rw [show (4:ℕ)=2*2 from rfl,pow_mul,sq_cube,← pow_mul]
  exact hr

theorem qgen : Subgroup.closure ({sQ,rQ} : Set Q) = ⊤ := by
  let C := Subgroup.closure ({sQ,rQ} : Set Q)
  have hs : sQ ∈ C := Subgroup.subset_closure (by simp)
  have hr : rQ ∈ C := Subgroup.subset_closure (by simp)
  have hp : proj p ∈ C := by
    have h : (rQ)⁻¹ * sQ = proj p := by
      unfold rQ sQ
      rw [map_mul proj (p*q),inv_mul_cancel_left]
    rw [← h]
    exact C.mul_mem (C.inv_mem hr) hs
  have hq : proj q ∈ C := by
    have h : (proj p)⁻¹ * rQ = proj q := by rw [rQ,map_mul,inv_mul_cancel_left]
    rw [← h]
    exact C.mul_mem (C.inv_mem hp) hr
  apply top_unique
  intro y _
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective H y
  change x ∈ C.comap proj
  apply PresentedGroup.generated_by (braidRels 3) (C.comap proj)
  intro i
  fin_cases i
  · exact hp
  · exact hq

def X : MatGroup := ⟨!![1,-1;0,1],by decide⟩
def Y : MatGroup := ⟨!![1,0;1,1],by decide⟩

theorem XYX : X * Y * X = S := by decide
theorem YXY : Y * X * Y = S := by decide
theorem XY : X * Y = S * T := by decide
theorem XY_six : (X*Y)^6 = 1 := by decide

def gen (i : Fin (3-1)) : MatGroup := if i.val = 0 then X else Y

theorem respects (w) (hw : w ∈ braidRels 3) : FreeGroup.lift gen w = 1 := by
  rcases hw with ⟨i,j,h,rfl⟩|⟨i,j,h,rfl⟩
  · fin_cases i <;> fin_cases j <;> norm_num at h
  · have hi : i = ⟨0,by decide⟩ := by apply Fin.ext; simp; omega
    have hj : j = ⟨1,by decide⟩ := by apply Fin.ext; simp; omega
    subst i j
    simp only [map_mul,map_inv,FreeGroup.lift_apply_of]
    exact mul_inv_eq_one.mpr (XYX.trans YXY.symm)

def braid : G3 →* MatGroup := PresentedGroup.toGroup respects
theorem braid_p : braid p = X := PresentedGroup.toGroup.of respects (x:=⟨0,by decide⟩)
theorem braid_q : braid q = Y := PresentedGroup.toGroup.of respects (x:=⟨1,by decide⟩)

theorem killed : H ≤ braid.ker := by
  apply Subgroup.normalClosure_le_normal
  intro x hx
  obtain rfl := Set.mem_singleton_iff.mp hx
  change (p*q)^6 ∈ braid.ker
  rw [MonoidHom.mem_ker,map_pow,map_mul,braid_p,braid_q,XY_six]

def rho : Q →* MatGroup := QuotientGroup.lift H braid killed

theorem rho_proj (x) : rho (proj x) = braid x := QuotientGroup.lift_mk H killed x
theorem rho_s : rho sQ = S := by rw [sQ,rho_proj,map_mul,map_mul,braid_p,braid_q,XYX]
theorem rho_r : rho rQ = S*T := by rw [rQ,rho_proj,map_mul,braid_p,braid_q,XY]

theorem rho_onto : Function.Surjective rho := by
  apply MonoidHom.range_eq_top.mp
  apply top_unique
  rw [← SpecialLinearGroup.SL2Z_generators,Subgroup.closure_le]
  intro m hm
  have hS : S ∈ rho.range := ⟨sQ,rho_s⟩
  have hR : S*T ∈ rho.range := ⟨rQ,rho_r⟩
  rcases hm with rfl | hm
  · exact hS
  · obtain rfl := Set.mem_singleton_iff.mp hm
    exact (show S⁻¹*(S*T) = T from inv_mul_cancel_left _ _) ▸
      rho.range.mul_mem (rho.range.inv_mem hS) hR

end BQ


namespace BQ

variable {G : Type*} [Group G]

/-- Products of the two positive letters, formed by appending on the right. -/
inductive Positive (s r : G) : G → Prop where
  | one : Positive s r 1
  | left {w} : Positive s r w → Positive s r (w * (s^2 * s * r))
  | right {w} : Positive s r w → Positive s r (w * (s^2 * s * r^2))

/-- Leave the exponent of the central factor unrestricted until the end. -/
private def Word (s r g : G) : Prop :=
  ∃ (a i j : ℕ) (w : G), i < 3 ∧ j < 2 ∧ Positive s r w ∧
    g = (s^2)^a * r^i * w * s^j

private lemma carry {s r w : G} (he : s^2 = r^3) (hw : Positive s r w) (a i : ℕ) :
    (s^2)^a * r^i * w * s^2 = (s^2)^(a+1) * r^i * w := by
  have hs : Commute s (s^2) := (Commute.refl s).pow_right _
  have hr : Commute r (s^2) := by
    rw [he]
    exact (Commute.refl r).pow_right _
  have hz := Commute.refl (s^2)
  have h : Commute w (s^2) := by
    induction hw with
    | one => exact Commute.one_left _
    | left _ ih => exact ih.mul_left ((hz.mul_left hs).mul_left hr)
    | right _ ih => exact ih.mul_left ((hz.mul_left hs).mul_left (hr.pow_left _))
  rw [(((hz.pow_left a).mul_left (hr.pow_left i)).mul_left h).eq, pow_succ' (s^2) a]
  simp only [mul_assoc]

private lemma append_s {s r g : G} (he : s^2 = r^3) (h : Word s r g) :
    Word s r (g * s) := by
  obtain ⟨a, i, j, w, hi, hj, hw, rfl⟩ := h
  interval_cases j
  · exact ⟨a, i, 1, w, hi, by decide, hw, by simp⟩
  · refine ⟨a+1, i, 0, w, hi, by decide, hw, ?_⟩
    rw [pow_one, pow_zero, mul_one, mul_assoc _ s s, ← pow_two, carry he hw]

private lemma append_r {s r g : G} (he : s^2 = r^3) (hc : s^4 = 1) (h : Word s r g) :
    Word s r (g * r) := by
  obtain ⟨a, i, j, w, hi, hj, hw, rfl⟩ := h
  interval_cases j
  · rw [pow_zero, mul_one]
    cases hw with
    | one =>
      by_cases h' : i+1 < 3
      · refine ⟨a, i+1, 0, 1, h', by decide, .one, ?_⟩
        simp only [pow_zero, mul_one, pow_succ r i, mul_assoc]
      · have hi' : i+1 = 3 := by omega
        refine ⟨a+1, 0, 0, 1, by decide, by decide, .one, ?_⟩
        simp only [pow_zero, mul_one]
        rw [mul_assoc, ← pow_succ, hi', ← he, pow_succ (s^2) a]
    | left h' =>
      refine ⟨a, i, 0, _, hi, by decide, h'.right, ?_⟩
      simp only [pow_zero, mul_one, pow_two, mul_assoc]
    | right h' =>
      refine ⟨a, i, 1, _, hi, by decide, h', ?_⟩
      have e : s^2 * s * r^2 * r = s := by
        rw [mul_assoc _ (r^2) r, ← pow_succ r 2, ← he]
        calc
          _ = s^4 * s := by group
          _ = s := by rw [hc, one_mul]
      rw [pow_one, mul_assoc _ _ r, mul_assoc _ _ r, e]
      simp only [mul_assoc]
  · refine ⟨a+1, i, 0, _, hi, by decide, hw.left, ?_⟩
    have hz : s^2 * s^2 = 1 := by rw [← pow_add]; exact hc
    rw [pow_one, pow_zero, mul_one]
    calc
      _ = ((s^2)^a * r^i * w * s^2 * s^2) * s * r := by
        rw [mul_assoc _ (s^2) (s^2), hz, mul_one]
      _ = _ := by rw [carry he hw]; simp only [mul_assoc]

/-- Existence of a positive middle word and bounded end factors for
the presentation with a common central involution. -/
theorem normal (s r : G) (he : s^2 = r^3) (hc : s^4 = 1)
    (hg : Subgroup.closure ({s,r} : Set G) = ⊤) (g : G) :
    ∃ (a i j : ℕ) (w : G), a < 2 ∧ i < 3 ∧ j < 2 ∧ Positive s r w ∧
      g = (s^2)^a * r^i * w * s^j := by
  have hs : s⁻¹ = s^3 := by
    calc
      _ = s^4 * s⁻¹ := by rw [hc, one_mul]
      _ = _ := by group
  have h6 : r^6 = 1 := by
    rw [show (6 : ℕ) = 3+3 by rfl, pow_add, ← he, ← pow_add]
    exact hc
  have hr : r⁻¹ = r^5 := by
    calc
      _ = r^6 * r⁻¹ := by rw [h6, one_mul]
      _ = _ := by group
  have hmem : g ∈ Subgroup.closure ({s,r} : Set G) := by rw [hg]; exact Subgroup.mem_top _
  have step : ∀ w, Word s r w → Word s r (w*g) ∧ Word s r (w*g⁻¹) := by
    induction hmem using Subgroup.closure_induction with
    | mem x hx =>
      intro w hw
      rcases Set.mem_insert_iff.mp hx with h | h
      · subst x
        rw [hs]
        refine ⟨append_s he hw, ?_⟩
        simpa only [pow_succ, pow_zero, one_mul, mul_assoc] using
          append_s he (append_s he (append_s he hw))
      · have e : x = r := h
        subst x
        rw [hr]
        refine ⟨append_r he hc hw, ?_⟩
        simpa only [pow_succ, pow_zero, one_mul, mul_assoc] using
          append_r he hc (append_r he hc (append_r he hc (append_r he hc (append_r he hc hw))))
    | one => intro w hw; simpa using hw
    | mul x y _ _ ih ik =>
      intro w hw
      rw [← mul_assoc, _root_.mul_inv_rev, ← mul_assoc]
      exact ⟨(ik _ (ih w hw).1).1, (ih _ (ik w hw).2).2⟩
    | inv x _ ih =>
      intro w hw
      rw [inv_inv]
      exact (ih w hw).symm
  have h1 : Word s r 1 := ⟨0, 0, 0, 1, by decide, by decide, .one, by simp⟩
  have h : Word s r g := by simpa only [one_mul] using (step 1 h1).1
  obtain ⟨a, i, j, w, hi, hj, hw, e⟩ := h
  refine ⟨a % 2, i, j, w, Nat.mod_lt _ (by decide), hi, hj, hw, ?_⟩
  have hz : (s^2)^2 = 1 := by rw [← pow_mul]; exact hc
  have ha : (s^2)^a = (s^2)^(a % 2) := by
    calc
      _ = (s^2)^(a % 2 + 2*(a/2)) := by rw [Nat.mod_add_div]
      _ = _ := by rw [pow_add, pow_mul, hz, one_pow, mul_one]
  rw [e, ha]

end BQ

namespace BQ
open ModularGroup

private abbrev good (U : MatGroup) : Prop :=
  1 ≤ U.val 0 0 ∧ 0 ≤ U.val 0 1 ∧ 0 ≤ U.val 1 0 ∧ 1 ≤ U.val 1 1

private theorem letterA : (rho (sQ^2 * sQ * rQ)).val = !![1,1;0,1] := by
  rw [map_mul,map_mul,map_pow,rho_s,rho_r]
  decide

private theorem letterB : (rho (sQ^2 * sQ * rQ^2)).val = !![1,0;1,1] := by
  rw [map_mul,map_mul,map_pow,map_pow,rho_s,rho_r]
  decide

/-- Every nonempty positive word has positive off-diagonal sum. -/
private theorem cone {w : Q} (h : Positive sQ rQ w) :
    good (rho w) ∧ ((rho w).val 0 1 + (rho w).val 1 0 = 0 → w = 1) := by
  induction h with
  | one => rw [map_one]; exact ⟨by decide, fun _ => rfl⟩
  | @left w hw ih =>
    obtain ⟨⟨h₀,h₁,h₂,h₃⟩,_⟩ := ih
    rw [map_mul]
    unfold good
    rw [Matrix.SpecialLinearGroup.coe_mul,letterA]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
       Matrix.cons_val_fin_one,mul_one,mul_zero,add_zero]
    exact ⟨⟨by omega,by omega,by omega,by omega⟩,by intro h; omega⟩
  | @right w hw ih =>
    obtain ⟨⟨h₀,h₁,h₂,h₃⟩,_⟩ := ih
    rw [map_mul]
    unfold good
    rw [Matrix.SpecialLinearGroup.coe_mul,letterB]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
       Matrix.cons_val_fin_one,mul_one,mul_zero,zero_add]
    exact ⟨⟨by omega,by omega,by omega,by omega⟩,by intro h; omega⟩

private theorem endpoints (a i j : ℕ) (ha : a < 2) (hi : i < 3) (hj : j < 2)
    (h : good (((S^2)^a * (S*T)^i)⁻¹ * (S^j)⁻¹)) : a = 0 ∧ i = 0 ∧ j = 0 := by
  revert h
  interval_cases a <;> interval_cases i <;> interval_cases j <;> decide

theorem rho_faithful : Function.Injective rho := by
  apply (MonoidHom.ker_eq_bot_iff rho).mp
  apply bot_unique
  intro x hx
  rw [MonoidHom.mem_ker] at hx
  obtain ⟨a,i,j,w,ha,hi,hj,hw,rfl⟩ := normal sQ rQ sq_cube four qgen x
  rw [map_mul,map_mul,map_mul,map_pow,map_pow,map_pow,map_pow,rho_s,rho_r] at hx
  have ew : rho w = ((S^2)^a * (S*T)^i)⁻¹ * (S^j)⁻¹ := by
    calc
      _ = ((S^2)^a * (S*T)^i)⁻¹ * (((S^2)^a * (S*T)^i * rho w) * S^j) * (S^j)⁻¹ := by
        rw [← mul_assoc _ _ (S^j), inv_mul_cancel_left, mul_inv_cancel_right]
      _ = _ := by rw [hx,mul_one]
  obtain ⟨hpos,hid⟩ := cone hw
  rw [ew] at hpos
  obtain ⟨rfl,rfl,rfl⟩ := endpoints a i j ha hi hj hpos
  simp only [pow_zero, one_mul, mul_one] at hx
  have hw1 := hid (by rw [hx]; decide)
  simp [hw1]

end BQ

namespace BQ

theorem kernel_closure (x : G3) (hb : braid x = 1) : x ∈ H := by
  apply (QuotientGroup.eq_one_iff x).mp
  apply rho_faithful
  change rho (proj x) = rho 1
  rw [rho_proj,hb,map_one]
/-- Commuting with the two generators suffices for centrality. -/
theorem twist_central (x : G3) : Commute x ((p*q)^6) := by
  let z := p*q*p
  have e : z = q*p*q := rel3
  have left : z*p = q*z := by
    calc
      _ = q*p*q*p := by rw [e]
      _ = _ := by simp only [z, mul_assoc]
  have right : z*q = p*z := by
    calc
      _ = p*(q*p*q) := by simp only [z,mul_assoc]
      _ = _ := by rw [← e]
  have z2 : z^2 = (p*q)^3 := by
    calc
      _ = z*(q*p*q) := by rw [pow_two,← e]
      _ = _ := by simp only [z, pow_succ, pow_zero, one_mul, mul_assoc]
  have hp : p * z^2 = z^2 * p := by
    rw [pow_two, ← mul_assoc p, ← right, mul_assoc, ← left, mul_assoc]
    simp only [z,mul_assoc]
  have hq : q * z^2 = z^2 * q := by
    rw [pow_two, ← mul_assoc q, ← left, mul_assoc, ← right, mul_assoc]
    simp only [z,mul_assoc]
  have hc : x ∈ Subgroup.centralizer ({z^2} : Set G3) := by
    apply PresentedGroup.generated_by (braidRels 3)
    intro i
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    fin_cases i
    · exact hp
    · exact hq
  have hh : Commute x (z^2) := Subgroup.mem_centralizer_singleton_iff.mp hc
  rw [show (6:ℕ)=3*2 by decide,pow_mul, ← z2]
  exact hh.pow_right 2

theorem kernel_power (x : G3) (hx : braid x = 1) :
    ∃ k : ℤ, x = (p*q) ^ (6*k) := by
  let z := (p*q)^6
  let C := Subgroup.zpowers z
  let : C.Normal := by
    constructor
    intro n hn g
    obtain ⟨k,rfl⟩ := Subgroup.mem_zpowers_iff.mp hn
    have h : Commute g (z^k) := (twist_central g).zpow_right k
    rw [h.eq, mul_inv_cancel_right]
    exact Subgroup.mem_zpowers_iff.mpr ⟨k,rfl⟩
  have hs : H ≤ C := Subgroup.normalClosure_le_normal (by
    intro y hy
    obtain rfl := Set.mem_singleton_iff.mp hy
    exact Subgroup.mem_zpowers z)
  obtain ⟨k,hk⟩ := Subgroup.mem_zpowers_iff.mp (hs (kernel_closure x hx))
  exact ⟨k,by rw [_root_.zpow_mul, zpow_ofNat]; exact hk.symm⟩

end BQ

end
namespace BQ
open BurauAux

theorem scalar (A : MatGroup) (hX : X * A = A * X) (hY : Y * A = A * Y) :
    A = 1 ∨ A * (X*Y)^3 = 1 := by
  have ex (i j : Fin 2) := congrArg (fun M : MatGroup => M.val i j) hX
  have ey (i j : Fin 2) := congrArg (fun M : MatGroup => M.val i j) hY
  have c := ex 0 0
  have b := ey 0 0
  have d := ex 0 1
  change (X.val * A.val) 0 0 = (A.val * X.val) 0 0 at c
  change (Y.val * A.val) 0 0 = (A.val * Y.val) 0 0 at b
  change (X.val * A.val) 0 1 = (A.val * X.val) 0 1 at d
  simp [Matrix.mul_apply,Fin.sum_univ_two,X,Y] at b c d
  have hb : A.val 0 1 = 0 := by linarith
  have hc : A.val 1 0 = 0 := by linarith
  have hd : A.val 1 1 = A.val 0 0 := by linarith
  have det := A.property
  rw [Matrix.det_fin_two,hb,hd] at det
  have sign : (A.val 0 0 - 1)*(A.val 0 0 + 1) = 0 := by linear_combination det
  rcases mul_eq_zero.mp sign with he|he
  · left
    have ha := sub_eq_zero.mp he
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hd,ha,hb,hc]
  · right
    have ha : A.val 0 0 = -1 := by linarith
    have hA : A = (X*Y)^3 := by
      apply Subtype.ext
      have hval : ((X*Y)^3).val = !![(-1:ℤ),0;0,-1] := by decide
      rw [hval]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hd,ha,hb,hc]
    rw [hA,← pow_add]
    exact XY_six

theorem central3 (x : G3) (hx : x ∈ Subgroup.center G3) (e : (expHom 3 x).toAdd = 0) : x = 1 := by
  have eq (y : G3) : braid y * braid x = braid x * braid y := by
    rw [← map_mul,← map_mul, Subgroup.mem_center_iff.mp hx y]
  have hp := eq p
  have hq := eq q
  rw [braid_p] at hp
  rw [braid_q] at hq
  rcases scalar (braid x) hp hq with h|h
  · obtain ⟨k,hk⟩ := kernel_power x h
    rw [hk,map_zpow,map_mul,p,q,expHom_sigma,expHom_sigma] at e
    simp at e
    have : k = 0 := by omega
    simp [hk,this]
  · have ht : braid (x * (p*q)^3) = 1 := by
      rw [map_mul,map_pow,map_mul,braid_p,braid_q,h]
    obtain ⟨k,hk⟩ := kernel_power _ ht
    have hv := congrArg (fun z => (expHom 3 z).toAdd) hk
    simp only [map_mul,map_pow,map_zpow,p,q,expHom_sigma] at hv
    simp [e] at hv
    omega

end BQ

namespace Tiny
open BurauAux
theorem below_two (n : ℕ) (hn : n < 2) (z : ArtinBraidGroup n) : z = 1 := by
  have h : z ∈ (⊥ : Subgroup (ArtinBraidGroup n)) := by
    apply PresentedGroup.generated_by (braidRels n)
    intro i
    have := i.isLt
    omega
  exact h

theorem two (z : ArtinBraidGroup 2) (h : (expHom 2 z).toAdd = 0) : z = 1 := by
  let p : ArtinBraidGroup 2 := sigma (n:=2) 0
  have iden : (zpowersHom _ p).comp (expHom 2) = MonoidHom.id _ := by
    apply PresentedGroup.ext (rels:=braidRels 2)
    intro i
    change zpowersHom _ p (expHom 2 (sigma i)) = sigma (n:=2) i
    rw [expHom_sigma,zpowersHom_apply]
    fin_cases i
    exact zpow_one _
  have e := DFunLike.congr_fun iden z
  rw [MonoidHom.comp_apply,zpowersHom_apply,h,zpow_zero,MonoidHom.id_apply] at e
  exact e.symm

end Tiny

end

namespace FourAct

abbrev K := FreeGroup Bool
def a : K := FreeGroup.of false
def b : K := FreeGroup.of true

noncomputable section

private def p : K →* K := FreeGroup.lift fun i => if i then a⁻¹ * b else a
private def p' : K →* K := FreeGroup.lift fun i => if i then a * b else a
private def q : K →* K := FreeGroup.lift fun i => if i then b * a⁻¹ * b else b
private def q' : K →* K := FreeGroup.lift fun i => if i then a else a * b⁻¹ * a

private def perm (f g : K →* K)
    (fg : f.comp g = MonoidHom.id _) (gf : g.comp f = MonoidHom.id _) : Equiv.Perm K where
  toFun := f
  invFun := g
  left_inv x := DFunLike.congr_fun gf x
  right_inv x := DFunLike.congr_fun fg x

def P : Equiv.Perm K :=
  perm p p'
    (by ext i; cases i <;> simp [p, p', a, b])
    (by ext i; cases i <;> simp [p, p', a, b])

def Q : Equiv.Perm K :=
  perm q q'
    (by ext i; cases i <;> simp [q, q', a, b])
    (by ext i; cases i <;> simp [q, q', a, b])

def R : Equiv.Perm K := P.trans (Equiv.mulLeft a)

@[simp] theorem P_a : P a = a := by change p a = a; simp [p,a]
@[simp] theorem P_b : P b = a⁻¹*b := by change p b = _; simp [p,a,b]
@[simp] theorem Q_a : Q a = b := by change q a = b; simp [q,a]
@[simp] theorem Q_b : Q b = b*a⁻¹*b := by change q b = _; simp [q,a,b]
theorem P_mul (x y : K) : P (x*y) = P x * P y := p.map_mul _ _
theorem Q_mul (x y : K) : Q (x*y) = Q x * Q y := q.map_mul _ _
theorem R_apply (x : K) : R x = a * P x := rfl

theorem relPQ : P * Q * P = Q * P * Q := by
  have he : (p.comp q).comp p = (q.comp p).comp q := by
    ext i
    cases i <;> simp [p, q, a, b] <;> group
  exact Equiv.ext (fun x => DFunLike.congr_fun he x)

theorem relPR : P * R = R * P := by
  ext x
  change P (R x) = R (P x)
  rw [R_apply, R_apply, P_mul, P_a]

theorem relQR : Q * R * Q = R * Q * R := by
  ext x
  have h : P (Q (P x)) = Q (P (Q x)) := DFunLike.congr_fun relPQ x
  change Q (R (Q x)) = R (Q (R x))
  rw [R_apply, R_apply, R_apply, Q_mul, Q_mul, P_mul, Q_a, P_b, h]
  group

theorem send_a (x : K) : (R * P⁻¹) x = a*x := by
  change R (P.symm x) = _
  rw [R_apply, Equiv.apply_symm_apply]

theorem send_b (x : K) : (Q * (R * P⁻¹) * Q⁻¹) x = b*x := by
  change Q ((R * P⁻¹) (Q.symm x)) = _
  rw [send_a, Q_mul, Q_a, Equiv.apply_symm_apply]

end

open FreeGroup in
theorem center_bot (w : K) (h : ∀ y, y*w = w*y) : w = 1 := by
  cases e : w.toWord with
  | nil =>
    rw [← (mk_toWord : mk w.toWord = w), e]
    rfl
  | cons c cs =>
    let t := !c.1
    have htc : t ≠ c.1 := by simp [t]
    have red : IsReduced ((t,true) :: c :: cs) := by
      rw [isReduced_cons_cons]
      have hw : IsReduced (c :: cs) := e ▸ isReduced_toWord
      simp [hw, htc]
    have hs := toWord_mul_sublist w (of t)
    rw [← h, toWord_mul, toWord_of, e] at hs
    change (reduce ((t,true) :: c :: cs)).Sublist ((c :: cs) ++ [(t,true)]) at hs
    rw [isReduced_iff_reduce_eq.mp red] at hs
    have he := hs.eq_of_length (by simp)
    exact (htc (congrArg Prod.fst (List.cons.inj he).1)).elim

end FourAct

namespace FourKer

open BraidsLinksMCG

abbrev B4 := ArtinBraidGroup 4
abbrev B3 := ArtinBraidGroup 3
abbrev K := FreeGroup Bool

def p : B4 := sigma (n := 4) 0
def q : B4 := sigma (n := 4) 1
def r : B4 := sigma (n := 4) 2

/-- The inverses of the two kernel generators of Kassel–Turaev,
Braid Groups, Exercise 1.1.10(b). -/
def a : B4 := r*p⁻¹
def b : B4 := q*a*q⁻¹
def embed : K →* B4 := FreeGroup.lift (fun i => if i then b else a)

@[simp] theorem embed_false : embed (FreeGroup.of false) = a :=
  by simp [embed]
@[simp] theorem embed_true : embed (FreeGroup.of true) = b :=
  by simp [embed]

private theorem adjacent {n : ℕ} (i j : Fin (n-1)) (h : j.val = i.val+1) :
    sigma (n := n) i * sigma j * sigma i = sigma j * sigma i * sigma j := by
  have hl : FreeGroup.of i * FreeGroup.of j * FreeGroup.of i *
      (FreeGroup.of j * FreeGroup.of i * FreeGroup.of j)⁻¹ ∈ braidRels n :=
    Or.inr ⟨i,j,h,rfl⟩
  have hv := PresentedGroup.one_of_mem hl
  rw [map_mul, map_inv, mul_inv_eq_one, map_mul, map_mul, map_mul, map_mul] at hv
  exact hv

theorem pqp : p*q*p = q*p*q := adjacent (n := 4) 0 1 rfl
theorem qrq : q*r*q = r*q*r := adjacent (n := 4) 1 2 rfl
theorem pr : p*r = r*p := by
  let i : Fin (4-1) := 0
  let j : Fin (4-1) := 2
  have hl : FreeGroup.of i * FreeGroup.of j * (FreeGroup.of i)⁻¹ * (FreeGroup.of j)⁻¹
      ∈ braidRels 4 := Or.inl ⟨i,j,by decide,rfl⟩
  have hv := PresentedGroup.one_of_mem hl
  rw [map_mul, map_inv, mul_inv_eq_one, map_mul, map_inv, mul_inv_eq_iff_eq_mul, map_mul] at hv
  exact hv

private def folded (i : Fin (4-1)) : B3 :=
  if i = 1 then sigma (n := 3) 1 else sigma (n := 3) 0

private theorem fold_rels (w) (hw : w ∈ braidRels 4) : FreeGroup.lift folded w = 1 := by
  rcases hw with ⟨i,j,h,rfl⟩ | ⟨i,j,h,rfl⟩
  · have hi : i ≠ 1 := by intro he; subst i; norm_num at h; omega
    have hj : j ≠ 1 := by intro he; subst j; norm_num at h; omega
    simp only [map_mul, map_inv, FreeGroup.lift_apply_of, folded, if_neg hi, if_neg hj]
    group
  · rw [map_mul, map_inv, mul_inv_eq_one]
    simp only [map_mul, FreeGroup.lift_apply_of]
    have he : i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 2 := by
      exact (show ∀ i j : Fin (4-1), j.val = i.val + 1 →
        i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 2 from by decide) i j h
    rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact adjacent (n := 3) 0 1 rfl
    · exact (adjacent (n := 3) 0 1 rfl).symm

def foldB : B4 →* B3 := PresentedGroup.toGroup fold_rels

theorem fold_sigma (i : Fin (4-1)) :
    foldB (sigma (n := 4) i) =
      if i = 1 then sigma (n := 3) 1 else sigma (n := 3) 0 :=
  PresentedGroup.toGroup.of fold_rels (x := i)

@[simp] theorem fold_p : foldB p = sigma (n := 3) 0 := fold_sigma 0
@[simp] theorem fold_q : foldB q = sigma (n := 3) 1 := fold_sigma 1
@[simp] theorem fold_r : foldB r = sigma (n := 3) 0 := fold_sigma 2

theorem fold_surj : Function.Surjective foldB := by
  apply MonoidHom.range_eq_top.mp
  apply top_unique
  intro y _
  apply PresentedGroup.generated_by (braidRels 3) foldB.range
  intro i
  fin_cases i
  · exact ⟨p,fold_p⟩
  · exact ⟨q,fold_q⟩

private def sectionGen (i : Fin (3-1)) : B4 := if i = 0 then p else q

private theorem section_rels (w) (hw : w ∈ braidRels 3) :
    FreeGroup.lift sectionGen w = 1 := by
  rcases hw with ⟨i,j,h,rfl⟩ | ⟨i,j,h,rfl⟩
  · fin_cases i <;> fin_cases j <;> norm_num at h
  · have hi : i = 0 := by apply Fin.ext; simp; omega
    have hj : j = 1 := by apply Fin.ext; simp; omega
    subst i j
    simp only [map_mul,map_inv,FreeGroup.lift_apply_of]
    exact mul_inv_eq_one.mpr pqp

def liftB : B3 →* B4 := PresentedGroup.toGroup section_rels

@[simp] theorem lift_zero : liftB (sigma (n := 3) 0) = p :=
  PresentedGroup.toGroup.of section_rels (x := 0)
@[simp] theorem lift_one : liftB (sigma (n := 3) 1) = q :=
  PresentedGroup.toGroup.of section_rels (x := 1)

theorem ap : a*p = r := by rw [a, inv_mul_cancel_right]
theorem pa : p*a*p⁻¹ = a := by
  unfold a
  rw [← mul_assoc, pr]
  group

theorem qa : q*a*q⁻¹ = b := rfl

theorem pb : p*b*p⁻¹ = a⁻¹*b := by
  have hk : a*(p*b)*(q*p) = b*p*(q*p) := by
    calc
      _ = (a*p)*q*(a*p) := by rw [← qa]; group
      _ = q*r*q := by rw [ap, qrq]
      _ = b*(q*p*q) := by rw [← ap, ← qa]; group
      _ = _ := by rw [← pqp]; group
  have h := mul_right_cancel hk
  calc
    _ = a⁻¹*(a*(p*b))*p⁻¹ := by group
    _ = _ := by rw [h]; group

theorem qb : q*b*q⁻¹ = b*a⁻¹*b := by
  have hc : a⁻¹*b = b⁻¹*(q*b*q⁻¹) := by
    calc
      _ = p*(q*(p*a*p⁻¹)*q⁻¹)*p⁻¹ := by rw [pa, qa, pb]
      _ = (p*q*p)*a*(p*q*p)⁻¹ := by group
      _ = q*(p*(q*a*q⁻¹)*p⁻¹)*q⁻¹ := by rw [pqp]; group
      _ = (q*a*q⁻¹)⁻¹*(q*b*q⁻¹) := by rw [qa, pb]; rw [← qa]; group
      _ = _ := by rw [qa]
  calc
    _ = b*(b⁻¹*(q*b*q⁻¹)) := by group
    _ = _ := by rw [← hc]; group

theorem pa_inv : p⁻¹*a*p = a := by
  calc
    _ = p⁻¹*(p*a*p⁻¹)*p := by rw [pa]
    _ = _ := by group

theorem pb_inv : p⁻¹*b*p = a*b := by
  calc
    _ = p⁻¹*((p*a*p⁻¹)*(p*b*p⁻¹))*p := by rw [pa, pb]; group
    _ = _ := by group

theorem qb_inv : q⁻¹*b*q = a := by rw [← qa]; group

theorem qa_inv : q⁻¹*a*q = a*b⁻¹*a := by
  calc
    _ = q⁻¹*((q*a*q⁻¹)*(q*b*q⁻¹)⁻¹*(q*a*q⁻¹))*q := by rw [qa, qb]; group
    _ = _ := by group

theorem a_mem : a ∈ embed.range := ⟨_, embed_false⟩
theorem b_mem : b ∈ embed.range := ⟨_, embed_true⟩

private theorem conj_word (g : B4) (ha : g*a*g⁻¹ ∈ embed.range)
    (hb : g*b*g⁻¹ ∈ embed.range) (x : B4) (hx : x ∈ embed.range) :
    g*x*g⁻¹ ∈ embed.range := by
  obtain ⟨w,rfl⟩ := hx
  let f := (MulAut.conj g).toMonoidHom.comp embed
  change f w ∈ embed.range
  induction w using FreeGroup.induction_on
  · rw [map_one]
    exact embed.range.one_mem
  · rename_i i
    change g * embed (FreeGroup.of i) * g⁻¹ ∈ embed.range
    cases i
    · rwa [embed_false]
    · rwa [embed_true]
  · rename_i i ih
    rw [map_inv]
    exact embed.range.inv_mem ih
  · rename_i i j hi hj
    rw [map_mul]
    exact embed.range.mul_mem hi hj

/-- The action by left multiplication and the inverse of the lifted fold
on the right. Preserving the image in both directions is a subgroup condition. -/
private def preserves (g : B4) : Prop :=
  ∀ x ∈ embed.range, g*x*(liftB (foldB g))⁻¹ ∈ embed.range

private theorem preserves_mul {g h : B4} (hg : preserves g) (hh : preserves h) :
    preserves (g*h) := by
  intro x hx
  have hm := hg _ (hh x hx)
  simpa only [map_mul, mul_inv_rev, mul_assoc] using hm

private def stable : Subgroup B4 where
  carrier := {g | preserves g ∧ preserves g⁻¹}
  one_mem' := by
    have hu : preserves 1 := by intro x hx; simpa using hx
    exact ⟨hu, by rwa [inv_one]⟩
  mul_mem' := by
    intro x y hx hy
    exact ⟨preserves_mul hx.1 hy.1, by rw [mul_inv_rev]; exact preserves_mul hy.2 hx.2⟩
  inv_mem' := by
    intro x hx
    exact ⟨hx.2, by rw [inv_inv]; exact hx.1⟩

private theorem stable_of_conj (g : B4) (hg : liftB (foldB g) = g)
    (ha : g*a*g⁻¹ ∈ embed.range) (hb : g*b*g⁻¹ ∈ embed.range)
    (ha' : g⁻¹*a*g ∈ embed.range) (hb' : g⁻¹*b*g ∈ embed.range) : g ∈ stable := by
  constructor
  · intro x hx
    rw [hg]
    exact conj_word g ha hb x hx
  · intro x hx
    rw [map_inv, map_inv, hg]
    exact conj_word g⁻¹ (by rwa [inv_inv]) (by rwa [inv_inv]) x hx

private theorem stable_p : p ∈ stable := by
  apply stable_of_conj p (by simp)
  · rw [pa]; exact a_mem
  · rw [pb]; exact embed.range.mul_mem (embed.range.inv_mem a_mem) b_mem
  · rw [pa_inv]; exact a_mem
  · rw [pb_inv]; exact embed.range.mul_mem a_mem b_mem

private theorem stable_q : q ∈ stable := by
  apply stable_of_conj q (by simp)
  · rw [qa]; exact b_mem
  · rw [qb]
    exact embed.range.mul_mem (embed.range.mul_mem b_mem (embed.range.inv_mem a_mem)) b_mem
  · rw [qa_inv]
    exact embed.range.mul_mem (embed.range.mul_mem a_mem (embed.range.inv_mem b_mem)) a_mem
  · rw [qb_inv]; exact a_mem

@[simp] theorem fold_a : foldB a = 1 := by simp [a]
@[simp] theorem fold_b : foldB b = 1 := by simp [b]

private theorem stable_r : r ∈ stable := by
  have ha : a ∈ stable := by
    constructor
    · intro x hx
      simpa using embed.range.mul_mem a_mem hx
    · intro x hx
      simpa using embed.range.mul_mem (embed.range.inv_mem a_mem) hx
  rw [← ap]
  exact stable.mul_mem ha stable_p

theorem split_word (z : B4) : z * (liftB (foldB z))⁻¹ ∈ embed.range := by
  have hall : z ∈ stable := by
    apply PresentedGroup.generated_by (braidRels 4) stable
    intro i
    fin_cases i
    · exact stable_p
    · exact stable_q
    · exact stable_r
  have hh : preserves z := hall.1
  simpa only [mul_one] using hh 1 embed.range.one_mem

theorem represented (z : B4) (h : foldB z = 1) : ∃ w : K, embed w = z := by
  change z ∈ embed.range
  simpa only [h, map_one, inv_one, mul_one] using split_word z

theorem fold_embed (w : K) : foldB (embed w) = 1 := by
  have he : foldB.comp embed = 1 := by
    apply FreeGroup.ext_hom
    intro i
    cases i <;> simp
  exact DFunLike.congr_fun he w

theorem kernel_eq : foldB.ker = embed.range := by
  ext z
  rw [MonoidHom.mem_ker]
  refine ⟨represented z, ?_⟩
  rintro ⟨w,rfl⟩
  exact fold_embed w

end FourKer

namespace FourKer
open BraidsLinksMCG BurauAux
noncomputable section

private def gen (i : Fin (4-1)) : Equiv.Perm K :=
  if i = 0 then FourAct.P else if i = 1 then FourAct.Q else FourAct.R

private theorem respects (w) (hw : w ∈ braidRels 4) : FreeGroup.lift gen w = 1 := by
  rcases hw with ⟨i,j,h,rfl⟩ | ⟨i,j,h,rfl⟩
  · rw [map_mul,map_inv,mul_inv_eq_one,map_mul,map_inv,mul_inv_eq_iff_eq_mul,map_mul]
    simp only [FreeGroup.lift_apply_of]
    have he : i = 0 ∧ j = 2 ∨ i = 2 ∧ j = 0 := by
      have e : i.val+1 < j.val ∨ j.val+1 < i.val := by omega
      exact (show ∀ i j : Fin (4-1), i.val+1 < j.val ∨ j.val+1 < i.val →
        i = 0 ∧ j = 2 ∨ i = 2 ∧ j = 0 from by decide) i j e
    rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact FourAct.relPR
    · exact FourAct.relPR.symm
  · rw [map_mul,map_inv,mul_inv_eq_one]
    simp only [map_mul,FreeGroup.lift_apply_of]
    have he : i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 2 := by
      exact (show ∀ i j : Fin (4-1), j.val = i.val + 1 →
        i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 2 from by decide) i j h
    rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact FourAct.relPQ
    · exact FourAct.relQR

def act : B4 →* Equiv.Perm K := PresentedGroup.toGroup respects
theorem act_p : act p = FourAct.P := PresentedGroup.toGroup.of respects (x := 0)
theorem act_q : act q = FourAct.Q := PresentedGroup.toGroup.of respects (x := 1)
theorem act_r : act r = FourAct.R := PresentedGroup.toGroup.of respects (x := 2)

def left : K →* Equiv.Perm K where
  toFun := Equiv.mulLeft
  map_one' := by ext x; exact one_mul x
  map_mul' := by intro x y; ext u; exact mul_assoc x y u

theorem translates : act.comp embed = left := by
  apply FreeGroup.ext_hom
  intro i
  cases i
  · rw [MonoidHom.comp_apply,embed_false,a,map_mul,map_inv,act_r,act_p]
    exact Equiv.ext FourAct.send_a
  · rw [MonoidHom.comp_apply,embed_true,b,a,map_mul,map_mul,map_mul,map_inv,map_inv,act_q,act_r,act_p]
    exact Equiv.ext FourAct.send_b

theorem translates_apply (w : K) : act (embed w) = left w :=
  DFunLike.congr_fun translates w

theorem exp_fold : (expHom 3).comp foldB = expHom 4 := by
  apply PresentedGroup.ext (rels:=braidRels 4)
  intro i
  change expHom 3 (foldB (sigma (n:=4) i)) = expHom 4 (sigma (n:=4) i)
  rw [fold_sigma,expHom_sigma]
  split <;> exact expHom_sigma ..

theorem central4 (z : B4) (hz : z ∈ Subgroup.center B4) (e : (expHom 4 z).toAdd = 0) :
    z = 1 := by
  have hc : foldB z ∈ Subgroup.center B3 := by
    apply Subgroup.mem_center_iff.mpr
    intro y
    obtain ⟨w,rfl⟩ := fold_surj y
    rw [← map_mul,← map_mul,Subgroup.mem_center_iff.mp hz w]
  have he : expHom 3 (foldB z) = expHom 4 z := DFunLike.congr_fun exp_fold z
  have hf := BQ.central3 _ hc (by rw [he,e])
  obtain ⟨w,rfl⟩ := represented z hf
  have hw : w = 1 := by
    apply FourAct.center_bot
    intro y
    have h := congrArg act (Subgroup.mem_center_iff.mp hz (embed y))
    rw [map_mul,map_mul,translates_apply,translates_apply] at h
    have hh := DFunLike.congr_fun h 1
    change y * (w * 1) = w * (y * 1) at hh
    simpa using hh
  rw [hw,map_one]

theorem result (n : ℕ) (hn : n ≤ 4) (z : ArtinBraidGroup n)
    (hz : z ∈ Subgroup.center (ArtinBraidGroup n)) (hρ : BurauFaithful.burauRep n z = 1) : z = 1 := by
  have e := exp_zero n z hρ
  interval_cases n
  · exact Tiny.below_two 0 (by decide) z
  · exact Tiny.below_two 1 (by decide) z
  · exact Tiny.two z e
  · exact BQ.central3 z hz e
  · exact central4 z hz e

end
end FourKer

open BurauFaithful

theorem solution (n : ℕ) (hn : n ≤ 4)
    (z : BraidsLinksMCG.ArtinBraidGroup n)
    (hz : z ∈ Subgroup.center (BraidsLinksMCG.ArtinBraidGroup n))
    (hρ : BurauFaithful.burauRep n z = 1) : z = 1 := by
  exact FourKer.result n hn z hz hρ
