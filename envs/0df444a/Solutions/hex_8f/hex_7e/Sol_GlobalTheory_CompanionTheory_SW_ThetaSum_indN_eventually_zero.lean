-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.ThetaSum.indN_eventually_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T00:57:19.501141+00:00
-- url     : https://prove2.me/submissions/fe175da9-bf59-4254-9cf9-83434ad0bae4

import Mathlib
import Definitions.hex_48.hex_97.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_CountData
import Definitions.hex_46.hex_a1.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FiniteAdeleTopologyStatement
import Definitions.hex_d7.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SummableGaussianCoset
import Definitions.hex_e6.hex_ea.Def_ReciprocityTheory_ThetaSummability_TailSumEstimates_LatSumPi
import Definitions.hex_32.hex_7b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ThetaSeriesSummable
import Theorems.hex_f7.hex_a8.Thm_GlobalTheory_CompanionTheory_SW_ThetaSum_exists_not_multiple
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_9c.hex_0d.Thm_GlobalTheory_T_mem_Oh_iff_and_nat_mul_properties


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology GlobalTheory.CompanionTheory.SW.Core
open scoped ENNReal NNReal MatrixGroups
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.ThetaSum
variable {F : Type} [Field F] [NumberField F] {ι : Type} [Fintype ι] [DecidableEq ι]
namespace GlobalTheory.CompanionTheory.SW.ThetaSum
theorem _root_.solution {gf : Matrix ι ι (A F)} (hu : IsUnit gf.det) {x : ι → F} (hx : x ≠ 0) :
    ∀ᶠ n : ℕ in Filter.atTop, indN gf (n + 1) (gf *ᵥ fun j => algebraMap F (A F) (x j)) = 0 := by
  obtain ⟨-, -, -, -, -, -, hInt, -, -, -⟩ := GlobalTheory.T.mem_Oh_iff_and_nat_mul_properties F
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hx
  obtain ⟨n₀, hn₀⟩ := exists_not_multiple (F := F) hj
  filter_upwards [Filter.eventually_ge_atTop n₀] with n hn
  refine Set.indicator_of_notMem (fun hm => ?_) _
  obtain ⟨z, hz, h⟩ := hm j
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec] at h
  have hNF : ((n + 1 : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero n)
  have hzz : z = algebraMap F (A F) (x j / ((n + 1 : ℕ) : F)) := by
    have h1 : algebraMap F (A F) ((n + 1 : ℕ) : F) * algebraMap F (A F) (x j / ((n + 1 : ℕ) : F)) =
        algebraMap F (A F) (x j) := by
      rw [← map_mul, mul_div_cancel₀ _ hNF]
    have h2 : algebraMap F (A F) (((n + 1 : ℕ) : F)⁻¹) * algebraMap F (A F) ((n + 1 : ℕ) : F) = 1 := by
      rw [← map_mul, inv_mul_cancel₀ hNF, map_one]
    have h3 : ((n + 1 : ℕ) : A F) = algebraMap F (A F) ((n + 1 : ℕ) : F) := by
      rw [map_natCast]
    rw [h3, ← h1] at h
    calc z = algebraMap F (A F) (((n + 1 : ℕ) : F)⁻¹) * algebraMap F (A F) ((n + 1 : ℕ) : F) * z := by
          rw [h2, one_mul]
      _ = algebraMap F (A F) (((n + 1 : ℕ) : F)⁻¹) * (algebraMap F (A F) ((n + 1 : ℕ) : F) * z) := by ring
      _ = algebraMap F (A F) (((n + 1 : ℕ) : F)⁻¹) * (algebraMap F (A F) ((n + 1 : ℕ) : F) *
            algebraMap F (A F) (x j / ((n + 1 : ℕ) : F))) := by rw [← h]
      _ = _ := by rw [← mul_assoc, h2, one_mul]
  rw [hzz] at hz
  obtain ⟨r, hr⟩ := (hInt _).1 hz
  refine hn₀ n hn r ?_
  rw [hr, mul_div_cancel₀ _ hNF]
end GlobalTheory.CompanionTheory.SW.ThetaSum
