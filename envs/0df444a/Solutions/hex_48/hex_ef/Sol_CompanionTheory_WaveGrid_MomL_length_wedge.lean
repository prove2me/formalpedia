-- Prove2me | solution 1 for CompanionTheory.WaveGrid.MomL.length_wedge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T02:51:19.882484+00:00
-- url     : https://prove2.me/submissions/49f4db97-6231-4412-ab85-88fdcfac4f8f

import Definitions.hex_29.hex_5a.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_BigCellDerivativeExpansionOfIsDSOfCoefOf
import Mathlib
import Definitions.hex_8a.hex_2c.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_ProductMoment
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_f0.hex_fc.Thm_GlobalTheory_TensLen_cmp_mulVec_wedge
import Theorems.hex_c5.hex_58.Thm_GlobalTheory_TensLen_sum_norm_wedge
import Theorems.hex_d8.hex_76.Thm_GlobalTheory_TopMinorWedge_cmp_mulVec_wedge


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset CompanionTheory.WaveGrid.Ball
open scoped InnerProductSpace ENNReal
noncomputable section
open CompanionTheory CompanionTheory.WaveGrid CompanionTheory.WaveGrid.MomL
variable {k r j : ℕ}
namespace CompanionTheory.WaveGrid.MomL
theorem _root_.solution (hj : j ≤ r) (z : Fin (2 * r + k + 1) → ℂ) (g : Mx k r) :
    ∑ J, ‖(cmp (j + 1) g⁻¹ *ᵥ wedge (fvL hj z)) J‖ ^ 2 =
      ∏ a : Fin (j + 1), lenA k r z g (Fin.castLE (by omega) a) ^ 2 := by
  rw [GlobalTheory.TensLen.cmp_mulVec_wedge, GlobalTheory.TensLen.sum_norm_wedge]
  refine Finset.prod_congr rfl fun a _ => ?_
  have e : ((fun b => (WithLp.toLp 2 (g⁻¹ *ᵥ fvL hj z b) : EuclideanSpace ℂ (Fin (2 * r + k + 1)))) '' {b | b < a}) =
      (fun b => (WithLp.toLp 2 (g⁻¹ *ᵥ Formalism.QuantumDeterminants.fvec k r z b) : EuclideanSpace ℂ (Fin (2 * r + k + 1)))) ''
        {b | b < Fin.castLE (by omega : j + 1 ≤ r + 1) a} := by
    ext y
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact ⟨Fin.castLE (by omega) b, hb, rfl⟩
    · rintro ⟨b, hb, rfl⟩
      have hb' : (b : ℕ) < a := hb
      exact ⟨⟨b, by omega⟩, hb', rfl⟩
  unfold lenA Formalism.HermitianLatticeCounting.ExpansionTerms.majorantDistance
  rw [e]
  rfl
end CompanionTheory.WaveGrid.MomL
