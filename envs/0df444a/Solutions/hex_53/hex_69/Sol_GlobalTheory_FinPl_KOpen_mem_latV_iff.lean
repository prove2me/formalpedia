-- Prove2me | solution 1 for GlobalTheory.FinPl.KOpen.mem_latV_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-09T00:01:30.864024+00:00
-- url     : https://prove2.me/submissions/218fff68-c084-4b58-ae63-43f770de52bf

import Mathlib
import Definitions.hex_11.hex_56.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HzUnit
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_18.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_OneSubIdemQMulSelf
import Definitions.hex_44.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_InLatticeStabilizerAtPlaceOfSupportedStabilizer
import Definitions.hex_80.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsOpenIsCompactLevelOffFinEmpty
import Definitions.hex_a8.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsCompactOpenLatticeStabilizerAtPlaces
import Theorems.hex_76.hex_01.Thm_GlobalTheory_FinPl_KOpen_e_mul_fin
import Theorems.hex_8d.hex_2b.Thm_GlobalTheory_FinPl_KOpen_exists_lift_latV
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_70.hex_f0.Thm_GlobalTheory_FinPl_mem_supportedOnPlacesIdeal_iff_components_zero_elsewhere
import Theorems.hex_0c.hex_6f.Thm_GlobalTheory_KStabBridge_exists_lift_latV
import Theorems.hex_27.hex_f8.Thm_GlobalTheory_KStabBridge_fin_mem_latHat
import Theorems.hex_4c.hex_bd.Thm_GlobalTheory_VacInert_parts_ext
import Theorems.hex_11.hex_94.Thm_GlobalTheory_VacStabFixed_parts_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.SeeSaw GlobalTheory.FinPl
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.FinPl GlobalTheory.FinPl.KOpen
variable {D : D7}
namespace GlobalTheory.FinPl.KOpen
theorem _root_.solution (S : HSp D) (L : Lat S) (P : Pl D → Prop) (y : Fin S.rank → AE D) (hy : ∀ i, y i ∈ idAt D P) :
    y ∈ latV S L P ↔ (finPart D ∘ y) ∈ latHat D.host.F D.host.E (L : Set (Fin S.rank → D.host.E)) := by
  refine ⟨fun h => GlobalTheory.KStabBridge.fin_mem_latHat S L P h, fun h => ?_⟩
  obtain ⟨y', hy', h1, h2⟩ := exists_lift_latV S L P h
  have : y' = y := funext fun i => GlobalTheory.VacStabFixed.parts_ext
    (by rw [((mem_supportedOnPlacesIdeal_iff_components_zero_elsewhere D P _).1 (h1 i)).1, ((mem_supportedOnPlacesIdeal_iff_components_zero_elsewhere D P _).1 (hy i)).1])
    (by rw [h2]; exact e_mul_fin (hy i))
  rwa [← this]
end GlobalTheory.FinPl.KOpen
