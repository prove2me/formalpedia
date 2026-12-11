-- Prove2me | solution 1 for P2M_GlobalTheory_SeeSaw_SplitLat_e__mem_d31f08f5b9e7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-11T04:58:05.495436+00:00
-- url     : https://prove2.me/submissions/f006941b-a5c2-4c34-a930-d3c8f6c19f85

import Mathlib
import Definitions.hex_f3.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_LineLatAt
import Definitions.hex_5c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_LevAtZ
import Definitions.hex_1d.hex_68.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSelfDualCHyperbolicExtensionLatticeConjStable
import Definitions.hex_95.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WittDecompositionCoreProjMulCoreEqOne
import Theorems.hex_f6.hex_36.Thm_GlobalTheory_SeeSaw_SplitLat_mem_splitL
import Theorems.hex_ba.hex_0d.Thm_P2M_GlobalTheory_SeeSaw_SplitLat_qX_e__badd3a4c9eac
import Theorems.hex_7f.hex_dc.Thm_P2M_GlobalTheory_SeeSaw_SplitLat_qY_e__fa2ffe7d6cc9
import Theorems.hex_cb.hex_2e.Thm_GlobalTheory_SeeSaw_SplitLat_wittZeroProjection_mul_dualBasis_eq_zero
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.LatPair GlobalTheory.SeeSaw GlobalTheory.FinPl ValuativeRel
open scoped TensorProduct nonZeroDivisors
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SeeSaw GlobalTheory.SeeSaw.SplitLat
variable {D : D7} {S S₀ : HSp D} {ρ : ℕ}
variable (d : HypDec S S₀ ρ)
variable {d} {L₀ : Lat S₀} {𝔟 : ℕ → FI D}
namespace GlobalTheory.SeeSaw.SplitLat
theorem _root_.solution {w : Fin ρ → D.host.E} (hw : ∀ i : Fin ρ, w i ∈ dualC (𝔟 i)) : d.e' *ᵥ w ∈ splitL d L₀ 𝔟 := by
  refine (mem_splitL d L₀ 𝔟 _).2 ⟨fun i => ?_, ?_, fun i => ?_⟩
  · rw [Matrix.mulVec_mulVec, qX_e', Matrix.zero_mulVec]
    show (0 : D.host.E) ∈ (𝔟 i : Submodule (𝓞 D.host.E) D.host.E); exact zero_mem _
  · rw [Matrix.mulVec_mulVec, wittZeroProjection_mul_dualBasis_eq_zero, Matrix.zero_mulVec]; exact zero_mem _
  · rw [Matrix.mulVec_mulVec, qY_e', Matrix.one_mulVec]; exact hw i
end GlobalTheory.SeeSaw.SplitLat
