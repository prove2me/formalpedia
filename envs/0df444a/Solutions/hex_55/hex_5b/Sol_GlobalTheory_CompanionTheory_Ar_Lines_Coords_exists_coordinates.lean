-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Lines.Coords.exists_coordinates
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T09:15:50.316184+00:00
-- url     : https://prove2.me/submissions/c8582236-2c55-4e65-bb3b-e40479487680

import Mathlib
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
import Definitions.hex_9f.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_GramMat
import Definitions.hex_ef.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_LinearIndependentCoordinatesDenominator
import Theorems.hex_bf.hex_b2.Thm_GlobalTheory_CompanionTheory_Ar_Lines_Coords_exists_relation
import Theorems.hex_98.hex_dc.Thm_GlobalTheory_CompanionTheory_Ar_Lines_Coords_relation_cross
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open NumberField TensorProduct GroundTheory.Heights₂.Heights GlobalTheory.CompanionTheory.Ar.Lines Matrix
open scoped ComplexOrder nonZeroDivisors
namespace GlobalTheory.CompanionTheory.Ar.Lines.Coords
variable {R : Type*} [CommRing R] [IsDomain R] {M : Type*} [AddCommGroup M] [Module R M]
private theorem coord_lemma (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K] {i : ℕ}
    {f : Fin i → M} (hf : LinearIndependent R f) {x : M} {D D' : R} {a a' : Fin i → R}
    (hD : D ≠ 0) (hD' : D' ≠ 0) (h : D • x = ∑ j, a j • f j) (h' : D' • x = ∑ j, a' j • f j)
    (j : Fin i) :
    algebraMap R K (a j) / algebraMap R K D = algebraMap R K (a' j) / algebraMap R K D' := by
  have hne : ∀ {E : R}, E ≠ 0 → algebraMap R K E ≠ 0 := fun hE h0 =>
    hE (IsFractionRing.injective R K (by rw [h0, map_zero]))
  rw [div_eq_div_iff (hne hD) (hne hD'), ← map_mul, ← map_mul, mul_comm (a j),
    relation_cross hf h h' j, mul_comm]
end GlobalTheory.CompanionTheory.Ar.Lines.Coords
end

set_option autoImplicit false
open NumberField TensorProduct GroundTheory.Heights₂.Heights GlobalTheory.CompanionTheory.Ar.Lines Matrix
open scoped ComplexOrder nonZeroDivisors
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Lines GlobalTheory.CompanionTheory.Ar.Lines.Coords
variable {R : Type*} [CommRing R] [IsDomain R] {M : Type*} [AddCommGroup M] [Module R M]
namespace GlobalTheory.CompanionTheory.Ar.Lines.Coords
theorem _root_.solution (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    [Module.Finite R M] [Module.IsTorsionFree R M] {i : ℕ} {f : Fin i → M}
    (hf : LinearIndependent R f) (hi : i = Module.finrank R M) :
    ∃ c : M →ₗ[R] (Fin i → K), Function.Injective c ∧ (∀ j, c (f j) = Pi.single j 1) ∧
      ∀ x, ∃ (D : R) (a : Fin i → R), D ≠ 0 ∧ D • x = ∑ j, a j • f j ∧
        ∀ j, algebraMap R K D * c x j = algebraMap R K (a j) := by
  classical
  choose Dx ax hDx hax using fun x => exists_relation hf hi x
  have hne : ∀ {D : R}, D ≠ 0 → algebraMap R K D ≠ 0 := fun hD h0 =>
    hD (IsFractionRing.injective R K (by rw [h0, map_zero]))
  have key : ∀ x (D : R) (a : Fin i → R), D ≠ 0 → D • x = ∑ j, a j • f j → ∀ j,
      algebraMap R K (ax x j) / algebraMap R K (Dx x) =
        algebraMap R K (a j) / algebraMap R K D :=
    fun x D a hD h j => coord_lemma K hf (hDx x) hD (hax x) h j
  let c : M →ₗ[R] (Fin i → K) :=
    { toFun := fun x j => algebraMap R K (ax x j) / algebraMap R K (Dx x)
      map_add' := fun x y => by
        funext j
        have hrel : (Dx x * Dx y) • (x + y) = ∑ j, (Dx y * ax x j + Dx x * ax y j) • f j := by
          rw [smul_add, mul_smul, mul_smul, smul_comm (Dx x) (Dx y) x, hax x, hax y,
            Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
          simp only [add_smul, mul_smul]
        dsimp only [Pi.add_apply]
        rw [key (x + y) _ _ (mul_ne_zero (hDx x) (hDx y)) hrel j,
          div_add_div _ _ (hne (hDx x)) (hne (hDx y))]
        simp only [map_add, map_mul]
        ring
      map_smul' := fun r x => by
        funext j
        have hrel : Dx x • (r • x) = ∑ j, (r * ax x j) • f j := by
          rw [smul_comm, hax x, Finset.smul_sum]
          simp only [mul_smul]
        dsimp only [Pi.smul_apply, RingHom.id_apply]
        rw [key (r • x) _ _ (hDx x) hrel j, Algebra.smul_def, map_mul]
        ring }
  have hc : ∀ x j, c x j = algebraMap R K (ax x j) / algebraMap R K (Dx x) := fun _ _ => rfl
  refine ⟨c, ?_, ?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    have ha : ∀ j, ax x j = 0 := fun j => by
      have := congrFun hx j
      rw [hc, Pi.zero_apply, div_eq_zero_iff] at this
      rcases this with h | h
      · exact IsFractionRing.injective R K (by rw [h, map_zero])
      · exact absurd h (hne (hDx x))
    have h0 : Dx x • x = 0 := by
      rw [hax x]
      simp [ha]
    exact (smul_eq_zero_iff_right (hDx x)).mp h0
  · intro j
    funext k
    have hrel : (1 : R) • f j = ∑ l, (Pi.single j (1 : R) : Fin i → R) l • f l := by
      rw [one_smul]
      simp [Pi.single_apply]
    rw [hc, key (f j) 1 _ one_ne_zero hrel k]
    by_cases hk : k = j
    · subst hk
      simp
    · simp [hk]
  · intro x
    exact ⟨Dx x, ax x, hDx x, hax x, fun j => by
      rw [hc]
      exact mul_div_cancel₀ _ (hne (hDx x))⟩
end GlobalTheory.CompanionTheory.Ar.Lines.Coords
