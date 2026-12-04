-- Prove2me | solution 1 for GlobalTheory.SplitHeckeAdj.norm_chi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T21:35:12.85902+00:00
-- url     : https://prove2.me/submissions/317b0b43-687c-48f2-b4be-d6b1e4b0e7f5

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_14.hex_05.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_SecondStepGluing
import Definitions.hex_25.hex_fe.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ValBasic
import Definitions.hex_36.hex_30.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_EmbRelExistsUnique
import Definitions.hex_41.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsAntiInvolutionOfChars
import Definitions.hex_20.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ClassPresDoubleCosetAdjointCommuteStatement
import Definitions.hex_f0.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotentsStatement
import Definitions.hex_0e.hex_36.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InvolutionSphericalHeckeAntiStatement
import Definitions.hex_ce.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlacesStatement
import Definitions.hex_a3.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DcOpCommOfCommute
import Theorems.hex_5f.hex_e2.Thm_GlobalTheory_SplitHeckeAdj_fin_lift
import Theorems.hex_50.hex_26.Thm_GlobalTheory_SplitHeckeAdj_mem_J
import Theorems.hex_68.hex_48.Thm_GlobalTheory_SplitHeckeAdj_chi_eq
import Theorems.hex_c3.hex_20.Thm_Formalism_L2_DIV_Inst_norm_one
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_29.hex_22.Thm_GlobalTheory_T_level_hyperspecial_trivialCharacter_splits_off_places


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Formalism.L2.Theta Formalism.L2.NTheta
open Formalism.IndefR Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Links
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SplitHeckeAdj
variable {D : D7}
variable (V : HSp D) (β : GL (Fin V.rank) (EAf D)) (Λ : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E))
  (L : Formalism.L2.DIV.LevDat D.host.E ℂ V.rank) (hβ : IsBaseFrame V β Λ 1)
include hβ
namespace GlobalTheory.SplitHeckeAdj
theorem _root_.solution (k : (levEnv V β L).J) : ‖((levEnv V β L).χ k : ℂ)‖ = 1 := by
  obtain ⟨k, hk⟩ := k
  obtain ⟨g, hg, rfl⟩ := fin_lift V k
  have h0 := (GlobalTheory.T.level_hyperspecial_trivialCharacter_splits_off_places V β Λ 1 (flag1L L) hβ).1 g ((mem_J V β L hg).1 hk)
  obtain ⟨n, hn, h⟩ := h0
  rw [chi_eq]
  have := congrArg norm h
  rw [norm_pow, norm_one] at this
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn.ne').1 this
end GlobalTheory.SplitHeckeAdj
