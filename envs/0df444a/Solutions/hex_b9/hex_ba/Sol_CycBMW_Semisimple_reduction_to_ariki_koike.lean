-- Prove2me | solution 1 for CycBMW.Semisimple.reduction_to_ariki_koike
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T08:56:47.368988+00:00
-- url     : https://prove2.me/submissions/4f629e86-9588-4437-9349-7a1a516e6f1e

import Mathlib
import Definitions.hex_80.hex_48.Def_CycBMW_Semisimple_Setting

open CycBMW.Semisimple

namespace P2M_b9ba10bf

open CycBMW.Semisimple

section Generic
variable {F : Type*} [Field F] {A : Type*} [Ring A] [Algebra F A]

theorem quad_aux (q : F) (hq : q ≠ 0) (g : A)
    (h : (g - algebraMap F A q) * (g + algebraMap F A q⁻¹) = 0) :
    g * g = 1 + algebraMap F A (delta q) * g := by
  rw [delta]
  simp only [Algebra.algebraMap_eq_smul_one, sub_mul, mul_add, smul_mul_assoc, mul_smul_comm,
    one_mul, mul_one, smul_sub, smul_smul, inv_mul_cancel₀ hq, one_smul] at h ⊢
  linear_combination (norm := module) h

theorem fi_aux (d : F) (g y : A) (hsq : g * g = 1 + algebraMap F A d * g) :
    g * y - g * y * g * g = algebraMap F A d * (g * y * g) * (0 - 1) := by
  rw [mul_assoc (g * y) g g, hsq]
  simp only [← Algebra.smul_def, mul_add, mul_one, mul_smul_comm, zero_sub, mul_neg]
  abel

theorem fii_aux (d : F) (g y : A) (hsq : g * g = 1 + algebraMap F A d * g) :
    y * g - g * (g * y * g) = algebraMap F A d * (0 - 1) * (g * y * g) := by
  rw [← mul_assoc g (g * y) g, ← mul_assoc g g y, hsq]
  simp only [← Algebra.smul_def, add_mul, one_mul, smul_mul_assoc, zero_sub, neg_mul, smul_neg]
  abel

theorem unit_aux (d : F) (g : A) (hsq : g * g = 1 + algebraMap F A d * g) : IsUnit g := by
  refine ⟨⟨g, g - algebraMap F A d, ?_, ?_⟩, rfl⟩
  · rw [mul_sub, hsq, Algebra.commutes]; abel
  · rw [sub_mul, hsq]; abel

end Generic

noncomputable section

variable {F : Type*} [Field F] (r n : ℕ) (q : F) (u : Fin r → F)

def gH (i : ℕ) : H F r n q u := RingQuot.mkAlgHom F (AKRel r n q u) (fg F n i)
def yH (j : ℕ) : H F r n q u := RingQuot.mkAlgHom F (AKRel r n q u) (fy F n j)

theorem gH_sq (hq : q ≠ 0) (i : ℕ) (hi : i < n - 1) :
    gH r n q u i * gH r n q u i = 1 + algebraMap F _ (delta q) * gH r n q u i := by
  apply quad_aux q hq
  have h := RingQuot.mkAlgHom_rel F (AKRel.a (F := F) (r := r) (n := n) (q := q) (u := u) i hi)
  simp only [map_mul, map_sub, map_add, AlgHom.commutes, map_zero] at h
  exact h

theorem gH_unit (hq : q ≠ 0) (i : ℕ) (hi : i < n - 1) : IsUnit (gH r n q u i) :=
  unit_aux _ _ (gH_sq r n q u hq i hi)

theorem yH_zero_unit (hu : ∀ i, u i ≠ 0) (hn : 1 ≤ n) : IsUnit (yH r n q u 0) := by
  have h := RingQuot.mkAlgHom_rel F (AKRel.g (F := F) (r := r) (n := n) (q := q) (u := u) hn)
  rw [map_list_prod, List.map_ofFn, map_zero] at h
  simp only [Function.comp_def, map_sub, AlgHom.commutes] at h
  change (List.ofFn fun l : Fin r => yH r n q u 0 - algebraMap F _ (u l)).prod = 0 at h
  set y := yH r n q u 0 with hy
  set P : Polynomial F :=
    (List.ofFn fun l : Fin r => Polynomial.X - Polynomial.C (u l)).prod with hPdef
  have hP : Polynomial.aeval y P = 0 := by
    rw [hPdef, map_list_prod, List.map_ofFn]
    simp only [Function.comp_def, map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
    exact h
  have hP0 : P.coeff 0 ≠ 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, hPdef, Polynomial.eval_list_prod, List.map_ofFn]
    simp only [Function.comp_def, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      zero_sub]
    rw [Ne, List.prod_eq_zero_iff]
    simp [List.mem_ofFn, hu]
  have h1 : Polynomial.aeval y P.divX * y + algebraMap F _ (P.coeff 0) = 0 := by
    have := congrArg (Polynomial.aeval y) (Polynomial.divX_mul_X_add P)
    rw [hP, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C] at this
    exact this
  have h2 : y * Polynomial.aeval y P.divX + algebraMap F _ (P.coeff 0) = 0 := by
    have := congrArg (Polynomial.aeval y) (Polynomial.X_mul_divX_add P)
    rw [hP, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C] at this
    exact this
  refine ⟨⟨y, (-(P.coeff 0)⁻¹) • Polynomial.aeval y P.divX, ?_, ?_⟩, rfl⟩
  · show y * ((-(P.coeff 0)⁻¹) • Polynomial.aeval y P.divX) = 1
    rw [mul_smul_comm, eq_neg_of_add_eq_zero_left h2]
    simp [Algebra.algebraMap_eq_smul_one, smul_smul, hP0]
  · show ((-(P.coeff 0)⁻¹) • Polynomial.aeval y P.divX) * y = 1
    rw [smul_mul_assoc, eq_neg_of_add_eq_zero_left h1]
    simp [Algebra.algebraMap_eq_smul_one, smul_smul, hP0]

theorem yH_unit (hq : q ≠ 0) (hu : ∀ i, u i ≠ 0) (j : ℕ) (hj : j < n) :
    IsUnit (yH r n q u j) := by
  induction j with
  | zero => exact yH_zero_unit r n q u hu (by omega)
  | succ k ih =>
    have hk : k < n - 1 := by omega
    have h := RingQuot.mkAlgHom_rel F (AKRel.f (F := F) (r := r) (n := n) (q := q) (u := u) k hk)
    simp only [map_mul] at h
    change yH r n q u (k+1) = gH r n q u k * yH r n q u k * gH r n q u k at h
    rw [h]
    exact ((gH_unit r n q u hq k hk).mul (ih (by omega))).mul (gH_unit r n q u hq k hk)

def genMap : Gen n → H F r n q u
  | Gen.T i => gH r n q u i.val
  | Gen.E _ => 0
  | Gen.X j => yH r n q u j.val
  | Gen.Xinv j => Ring.inverse (yH r n q u j.val)

def phiF : FreeAlgebra F (Gen n) →ₐ[F] H F r n q u := FreeAlgebra.lift F (genMap r n q u)

lemma phiF_fT (i : ℕ) : phiF r n q u (fT F n i) = gH r n q u i := by
  unfold fT
  split_ifs with h
  · simp [phiF, genMap]
  · simp [gH, fg, h]

lemma phiF_fE (i : ℕ) : phiF r n q u (fE F n i) = 0 := by
  unfold fE
  split_ifs with h
  · simp [phiF, genMap]
  · simp

lemma phiF_fX (j : ℕ) : phiF r n q u (fX F n j) = yH r n q u j := by
  unfold fX
  split_ifs with h
  · simp [phiF, genMap]
  · simp [yH, fy, h]

lemma phiF_fXinv (j : ℕ) : phiF r n q u (fXinv F n j) = Ring.inverse (yH r n q u j) := by
  unfold fXinv
  split_ifs with h
  · simp [phiF, genMap]
  · simp [yH, fy, h]

theorem phiF_rel (ε : ℤˣ) (hq : q ≠ 0) (hu : ∀ i, u i ≠ 0) :
    ∀ ⦃x y⦄, Rel r n q u ε x y → phiF r n q u x = phiF r n q u y := by
  intro x y hxy
  cases hxy with
  | a_left i hi =>
    simp only [map_mul, map_one, phiF_fX, phiF_fXinv]
    exact Ring.mul_inverse_cancel _ (yH_unit r n q u hq hu i hi)
  | a_right i hi =>
    simp only [map_mul, map_one, phiF_fX, phiF_fXinv]
    exact Ring.inverse_mul_cancel _ (yH_unit r n q u hq hu i hi)
  | b i hi =>
    simp only [map_mul, map_one, map_sub, map_add, map_pow, AlgHom.commutes, phiF_fT, phiF_fE,
      mul_zero, add_zero]
    rw [pow_two, gH_sq r n q u hq i hi]; abel
  | c_i i j hi hj hij =>
    have h := RingQuot.mkAlgHom_rel F
      (AKRel.b (F := F) (r := r) (n := n) (q := q) (u := u) i j hi hj hij)
    simp only [map_mul] at h
    simp only [map_mul, phiF_fT]
    exact h
  | c_ii i hi =>
    have h := RingQuot.mkAlgHom_rel F (AKRel.c (F := F) (r := r) (n := n) (q := q) (u := u) i hi)
    simp only [map_mul] at h
    simp only [map_mul, phiF_fT]
    exact h
  | c_iii i j hi hj hji hji' =>
    have h := RingQuot.mkAlgHom_rel F
      (AKRel.d (F := F) (r := r) (n := n) (q := q) (u := u) i j hi hj hji hji')
    simp only [map_mul] at h
    simp only [map_mul, phiF_fT, phiF_fX]
    exact h
  | d i hi => simp [phiF_fE]
  | e i j hi hj =>
    have h := RingQuot.mkAlgHom_rel F
      (AKRel.e (F := F) (r := r) (n := n) (q := q) (u := u) i j hi hj)
    simp only [map_mul] at h
    simp only [map_mul, phiF_fX]
    exact h
  | f_i i hi =>
    have h := RingQuot.mkAlgHom_rel F (AKRel.f (F := F) (r := r) (n := n) (q := q) (u := u) i hi)
    simp only [map_mul] at h
    change yH r n q u (i+1) = gH r n q u i * yH r n q u i * gH r n q u i at h
    simp only [map_mul, map_sub, map_one, AlgHom.commutes, phiF_fT, phiF_fX, phiF_fE]
    rw [h]
    exact fi_aux _ _ _ (gH_sq r n q u hq i hi)
  | f_ii i hi =>
    have h := RingQuot.mkAlgHom_rel F (AKRel.f (F := F) (r := r) (n := n) (q := q) (u := u) i hi)
    simp only [map_mul] at h
    change yH r n q u (i+1) = gH r n q u i * yH r n q u i * gH r n q u i at h
    simp only [map_mul, map_sub, map_one, AlgHom.commutes, phiF_fT, phiF_fX, phiF_fE]
    rw [h]
    exact fii_aux _ _ _ (gH_sq r n q u hq i hi)
  | g a hn => simp [phiF_fE]
  | h_i_left i hi => simp [phiF_fE]
  | h_i_right i hi => simp [phiF_fE]
  | h_ii_left i hi => simp [phiF_fE]
  | h_ii_right i hi => simp [phiF_fE]
  | i_i i hi => simp [phiF_fE]
  | i_ii i hi => simp [phiF_fE]
  | j_left i hi => simp [phiF_fE]
  | j_right i hi => simp [phiF_fE]
  | k hn =>
    have h := RingQuot.mkAlgHom_rel F (AKRel.g (F := F) (r := r) (n := n) (q := q) (u := u) hn)
    rw [map_list_prod, List.map_ofFn, map_zero] at h
    rw [map_list_prod, List.map_ofFn, map_zero]
    simp only [Function.comp_def, map_sub, AlgHom.commutes, phiF_fX] at h ⊢
    exact h

def psiB (ε : ℤˣ) (hq : q ≠ 0) (hu : ∀ i, u i ≠ 0) : B F r n q u ε →ₐ[F] H F r n q u :=
  RingQuot.liftAlgHom F ⟨phiF r n q u, phiF_rel r n q u ε hq hu⟩

def secMap : AKGen n → FreeAlgebra F (Gen n)
  | AKGen.g i => FreeAlgebra.ι F (Gen.T i)
  | AKGen.y j => FreeAlgebra.ι F (Gen.X j)

theorem psiB_surj (ε : ℤˣ) (hq : q ≠ 0) (hu : ∀ i, u i ≠ 0) :
    Function.Surjective (psiB r n q u ε hq hu) := by
  let sec : FreeAlgebra F (AKGen n) →ₐ[F] B F r n q u ε :=
    (RingQuot.mkAlgHom F (Rel r n q u ε)).comp (FreeAlgebra.lift F (secMap (F := F) n))
  have hcomp : (psiB r n q u ε hq hu).comp sec = RingQuot.mkAlgHom F (AKRel r n q u) := by
    apply FreeAlgebra.hom_ext
    funext a
    cases a with
    | g i => simp [sec, psiB, phiF, genMap, gH, fg, secMap]
    | y j => simp [sec, psiB, phiF, genMap, yH, fy, secMap]
  intro x
  obtain ⟨a, rfl⟩ := RingQuot.mkAlgHom_surjective F (AKRel r n q u) x
  exact ⟨sec a, by rw [← hcomp]; rfl⟩

end

end P2M_b9ba10bf

theorem solution {F : Type*} [Field F] (r n : ℕ) (hr : 2 ≤ r) (hn : 2 ≤ n)
    (q : F) (u : Fin r → F) (ε : ℤˣ) (hq : q ≠ 0) (hq2 : q ^ 2 ≠ 1)
    (hu : ∀ i, u i ≠ 0) (hinj : Function.Injective u) :
    ¬ IsSemisimpleRing (H F r n q u) → ¬ IsSemisimpleRing (B F r n q u ε) := by
  intro hH hB
  apply hH
  have := hB
  exact (P2M_b9ba10bf.psiB r n q u ε hq hu).toRingHom.isSemisimpleRing_of_surjective
    (P2M_b9ba10bf.psiB_surj r n q u ε hq hu)
