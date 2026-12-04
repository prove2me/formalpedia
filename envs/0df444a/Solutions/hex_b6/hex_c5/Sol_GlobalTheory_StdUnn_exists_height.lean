-- Prove2me | solution 1 for GlobalTheory.StdUnn.exists_height
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T20:12:56.177777+00:00
-- url     : https://prove2.me/submissions/29ddbb5d-1242-435d-8f36-696169ae21bc

import Mathlib
import Definitions.hex_f7.hex_c8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__SiegelWeilUnitarySchrodinger_b1606ba69d90bc85
import Definitions.hex_c3.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HalfData
import Definitions.hex_6b.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContinuousLeviBlock
import Theorems.hex_c1.hex_29.Thm_GlobalTheory_StdUnn_HeightExists_continuous_leviBlock
import Theorems.hex_86.hex_f5.Thm_GlobalTheory_StdUnn_HeightExists_continuous_detGL
import Theorems.hex_31.hex_d2.Thm_GlobalTheory_StdUnn_HeightExists_isCompact_K
import Theorems.hex_d0.hex_24.Thm_GlobalTheory_StdUnn_HeightExists_isClosed_P
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_8a.hex_7d.Thm_GlobalTheory_Doubling_continuous_absE
import Theorems.hex_c7.hex_48.Thm_GlobalTheory_Doubling_iwAbs_mul_of_triv
import Theorems.hex_53.hex_35.Thm_GlobalTheory_Doubling_triv_of_isCompact
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.Core.Rk.SWLaw GlobalTheory.Core.Rk.SW GlobalTheory.StdUnn
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.StdUnn
open HeightExists
namespace GlobalTheory.StdUnn
theorem _root_.solution : ∀ (D : D7) (n : ℕ), ∃ H : G D n → ℝ≥0, IsHeight H := by
  intro D n
  let δ : P D n →* ℝ≥0 := (absA D).comp (Matrix.GeneralLinearGroup.det.comp leviBlock)
  have hc : Continuous δ := continuous_absE.comp (continuous_detGL.comp continuous_leviBlock)
  haveI := t2Space_adeleRing' (F := D.host.F)
  have ht := triv_of_isCompact (δ := δ) isClosed_P hc isCompact_K
  refine ⟨iwAbs δ (K D n), fun p hp a ha k hk => ?_⟩
  rw [show a = leviBlock (D := D) (n := n) ⟨p, hp⟩ from Units.ext ha.symm]
  exact iwAbs_mul_of_triv ht ⟨p, hp⟩ hk
end GlobalTheory.StdUnn
