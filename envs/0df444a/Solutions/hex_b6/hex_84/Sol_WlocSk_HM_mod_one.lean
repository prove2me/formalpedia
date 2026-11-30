-- Prove2me | solution 1 for WlocSk.HM.mod_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T18:41:28.935867+00:00
-- url     : https://prove2.me/submissions/e4c95fae-d48d-4c71-87ef-7a3699519047

import Definitions.hex_1b.hex_c0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_StarOfInv
import Definitions.hex_9b.hex_70.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_ProductDecompositionHolds
import Definitions.hex_f3.hex_98.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_DDMulApply
import Definitions.hex_46.hex_6f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_NilradicalUnimodularConjInvariant
import Theorems.hex_6a.hex_bd.Thm_WlocSk_HM_mod_auto
import Theorems.hex_23.hex_e6.Thm_WlocSk_HM_mod_bound
import Theorems.hex_7f.hex_b5.Thm_WlocSk_HM_dE_cont
import Theorems.hex_96.hex_c9.Thm_WlocSk_HM_dE_symm_cont
import Theorems.hex_f8.hex_cd.Thm_WlocSk_HM_dE_tendsto
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_cd.hex_83.Thm_Formalism_MainNotions_OnePlaceEstimates_GridOK_exists
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Topology Filter
open scoped ENNReal NNReal Pointwise
open WlocSk WlocSk.HM
open Formalism.QuantumDeterminants Formalism.MainNotions.S
variable {k r : ℕ}
namespace WlocSk.HM
theorem _root_.solution (hB : NWtUpper) (g : GN k r) : Measure.modularCharacter g = 1 := by
  obtain ⟨K, hK, B, hBd⟩ := mod_bound (k := k) (r := r)
  have hpow : ∀ x : GN k r, ∀ p : ℕ, Measure.modularCharacter x ^ p ≤ B := by
    intro x p
    obtain ⟨n, hn⟩ := ((dE_tendsto hB (x ^ p)).eventually hK).exists
    have h1 := hBd _ hn
    rw [mod_auto (dE k r n) (dE_cont n) (dE_symm_cont n), map_pow] at h1
    exact h1
  have hle : ∀ x : GN k r, Measure.modularCharacter x ≤ 1 := by
    intro x
    by_contra hx
    push Not at hx
    obtain ⟨p, hp⟩ := pow_unbounded_of_one_lt B hx
    exact absurd (hpow x p) (not_le.mpr hp)
  have hprod : Measure.modularCharacter g * Measure.modularCharacter g⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel, map_one]
  apply le_antisymm (hle g)
  calc (1 : ℝ≥0) = Measure.modularCharacter g * Measure.modularCharacter g⁻¹ := hprod.symm
    _ ≤ Measure.modularCharacter g * 1 := mul_le_mul_of_nonneg_left (hle g⁻¹) zero_le
    _ = Measure.modularCharacter g := mul_one _
end WlocSk.HM
