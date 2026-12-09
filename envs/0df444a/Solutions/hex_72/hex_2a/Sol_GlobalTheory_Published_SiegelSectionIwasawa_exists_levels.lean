-- Prove2me | solution 1 for GlobalTheory.Published.SiegelSectionIwasawa.exists_levels
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-09T17:39:34.024132+00:00
-- url     : https://prove2.me/submissions/a99955fc-9688-4c03-b149-55dd1bb7de6f

import Mathlib
import Definitions.hex_bb.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__EisensteinResidue_55541319c20c5c51
import Definitions.hex_fd.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicIwasawaDecompositionWittIsotropicStabilize
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Definitions.hex_cb.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExtensionAdeleRealComponentsCmType
import Definitions.hex_60.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsIsParamFunOne
import Definitions.hex_13.hex_27.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_SphericalSectionOfMemCompact
import Definitions.hex_71.hex_d2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__SiegelSectionLeviMulEqAbsDetPow_457a9cbf5f122710
import Theorems.hex_99.hex_3b.Thm_GlobalTheory_Published_SiegelSectionIwasawa_hasIw_of_good
import Theorems.hex_54.hex_fe.Thm_GlobalTheory_Published_SiegelSectionIwasawa_exists_frame
import Theorems.hex_39.hex_49.Thm_GlobalTheory_Published_SiegelSectionIwasawa_mem_lat
import Theorems.hex_e8.hex_54.Thm_GlobalTheory_Published_SiegelSectionIwasawa_isLattice_lat
import Theorems.hex_05.hex_e2.Thm_GlobalTheory_Published_SiegelSectionIwasawa_selfDual_lat
import Theorems.hex_47.hex_d0.Thm_Formalism_DivisionValues_ConjugateWeightGram_exists_frame
import Theorems.hex_d9.hex_1f.Thm_GlobalTheory_AdelicMatLat_isLattice_lat
import Theorems.hex_af.hex_15.Thm_GlobalTheory_AdelicMatLat_mem_lat
import Theorems.hex_cc.hex_de.Thm_GlobalTheory_AdelicU_SelfDual_exists_frame
import Theorems.hex_e3.hex_e7.Thm_GlobalTheory_AdelicU_SelfDual_isSelfDualAt_frameLat
import Theorems.hex_6d.hex_6f.Thm_GlobalTheory_DescentPairing_exists_frame
import Theorems.hex_3e.hex_6e.Thm_GlobalTheory_Doubling_exists_isMaj
import Theorems.hex_6c.hex_47.Thm_GlobalTheory_HyperbolicCusp_mem_lat
import Theorems.hex_05.hex_a0.Thm_GlobalTheory_InertIwasawaIso_exists_frame
import Theorems.hex_e7.hex_b9.Thm_GlobalTheory_LatticeMinuscule_exists_frame
import Theorems.hex_26.hex_6f.Thm_GlobalTheory_NormSum_AdLattice_mem_lat
import Theorems.hex_16.hex_32.Thm_GlobalTheory_RegSW_Model_exists_isMaj
import Theorems.hex_52.hex_32.Thm_GlobalTheory_SelfDualGenus_exists_frame
import Theorems.hex_02.hex_14.Thm_GlobalTheory_SplitFrame_exists_frame
import Theorems.hex_4b.hex_01.Thm_GlobalTheory_UnramSelfDual_exists_frame
import Theorems.hex_75.hex_07.Thm_GlobalTheory_VeryAmplePow_exists_frame
import Theorems.hex_32.hex_48.Thm_GlobalTheory_VolPairExists_exists_frame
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
open scoped Matrix NNReal TensorProduct Classical ComplexOrder
open MeasureTheory NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.Eis GlobalTheory.MixModel GlobalTheory.RegSW
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.RegSch
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.SiegelSectionIwasawa
variable {D : D7}
variable {V V₀ : HSp D} {r : ℕ} (d : HypDec V V₀ r)
variable {L₀ : Submodule (𝓞 D.host.E) (Fin V₀.rank → D.host.E)}
namespace GlobalTheory.Published.SiegelSectionIwasawa
theorem _root_.solution : ∃ (l : Lvl V) (l₀ : Lvl V₀), l.Good ∧ l₀.Good ∧ Compat d l l₀ ∧ HasIw d l.K := by
  obtain ⟨a, ha⟩ := exists_isMaj V₀
  have h₀ : (⟨frameLat V₀, a⟩ : Lvl V₀).Good := ⟨isLattice_frameLat_host V₀, SelfDual.isSelfDualAt_frameLat D V₀, ha⟩
  obtain ⟨c, hc, e⟩ := exists_frame d ⟨frameLat V₀, a⟩ ha
  have h : (⟨lat d (frameLat V₀), c⟩ : Lvl V).Good := ⟨isLattice_lat d h₀.1, selfDual_lat d h₀.1 h₀.2.1, hc⟩
  exact ⟨_, _, h, h₀, ⟨fun _ => mem_lat d, e⟩, hasIw_of_good d _ h⟩
end GlobalTheory.Published.SiegelSectionIwasawa
