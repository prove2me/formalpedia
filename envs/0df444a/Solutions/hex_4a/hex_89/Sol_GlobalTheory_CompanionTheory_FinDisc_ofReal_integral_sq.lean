-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FinDisc.ofReal_integral_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T03:14:41.005563+00:00
-- url     : https://prove2.me/submissions/f4a3a2f8-4aee-4538-b192-4e49df88641b

import Mathlib
import Definitions.hex_98.hex_ac.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_InfinitesimalCharacterGlue
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_53.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfIsOpenStab
import Definitions.hex_74.hex_88.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteInterCompact
import Definitions.hex_fc.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelSumBoundUniform
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Rs PositivityTheory.Rg.BcB.SpectralAccumulation
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FinDisc
namespace GlobalTheory.CompanionTheory.FinDisc
theorem _root_.solution {X : Type*} [MeasurableSpace X] {ν : Measure X} {f : X → ℂ} (hf : MemLp f 2 ν) :
    ENNReal.ofReal (∫ x, ‖f x‖ ^ 2 ∂ν) = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂ν := by
  have hi : Integrable (fun x => ‖f x‖ ^ 2) ν := (memLp_two_iff_integrable_sq_norm hf.1).1 hf
  rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x => by positivity)]
  congr 1
  funext x
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
end GlobalTheory.CompanionTheory.FinDisc
