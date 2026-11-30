-- Prove2me | solution 1 for RootFieldNumerics.EffN.exists_smooth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:55:37.890135+00:00
-- url     : https://prove2.me/submissions/67198d90-094c-4287-a995-91c19ff68461

import Mathlib
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_2f.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_ExistsUniqueStatement
import Definitions.hex_97.hex_c3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_HeckeSectionsIsotropicCommutatorPairingPower
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_7d.hex_0b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_KleimanSt
import Definitions.hex_ed.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedF
import Definitions.hex_0b.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_LogIntegralMultilinearStatement
import Definitions.hex_86.hex_d1.Def_Development_WeilBound_CoreStatements_FlagImmersions_ExistsSmooth
import Theorems.hex_c9.hex_6e.Thm_RootFieldNumerics_EffN_smooth_comb
import Theorems.hex_19.hex_4e.Thm_RootFieldNumerics_EffN_comb_a
import Theorems.hex_33.hex_49.Thm_GlobalTheory_CompanionTheory_Ar_Top_GeoMix_smooth_comb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology GlobalTheory.CompanionTheory.Ar.Top
noncomputable section
open RootFieldNumerics RootFieldNumerics.EffN
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace RootFieldNumerics.EffN
theorem _root_.solution (b : K → ℤ) : ∃ B : HermLine ι, IsSmoothHerm B ∧ B.a = b := by
  classical
  let ℓ : K → HermLine ι := fun k =>
    { a := Pi.single k 1
      h := fun z => Real.sqrt (∑ i, ‖z ⟨k, i⟩‖ ^ 2)
      pos := by
        intro z hz
        obtain ⟨i, hi⟩ := hz k
        apply Real.sqrt_pos.mpr
        exact Finset.sum_pos' (fun _ _ => by positivity)
          ⟨i, Finset.mem_univ _, pow_pos (norm_pos_iff.mpr hi) 2⟩
      smul := by
        intro c z hc
        have hprod : ∏ k', ‖c k'‖ ^ ((Pi.single k (1 : ℤ) : K → ℤ) k') = ‖c k‖ := by
          rw [Fintype.prod_eq_single k]
          · simp
          · intro k' hk'
            simp [Pi.single_apply, hk']
        rw [hprod]
        simp only [norm_mul, mul_pow]
        rw [← Finset.mul_sum, Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)] }
  refine ⟨combLine ℓ b, smooth_comb (fun k => ?_) b, ?_⟩
  · show ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun z : (k : K) × ι k → ℂ => Real.sqrt (∑ i, ‖z ⟨k, i⟩‖ ^ 2))
      {z : (k : K) × ι k → ℂ | ∀ k, ∃ i, z ⟨k, i⟩ ≠ 0}
    apply ContDiffOn.sqrt
    · exact (ContDiff.sum (fun i _ => (contDiff_norm_sq ℂ).comp
        (contDiff_apply (𝕜 := ℝ) (E := ℂ) (⟨k, i⟩ : (k : K) × ι k)))).contDiffOn
    · intro z hz
      obtain ⟨i, hi⟩ := hz k
      exact (Finset.sum_pos' (fun _ _ => by positivity)
        ⟨i, Finset.mem_univ _, pow_pos (norm_pos_iff.mpr hi) 2⟩).ne'
  · rw [comb_a]
    funext k'
    simp [ℓ, Finset.sum_apply, Pi.single_apply]
end RootFieldNumerics.EffN
