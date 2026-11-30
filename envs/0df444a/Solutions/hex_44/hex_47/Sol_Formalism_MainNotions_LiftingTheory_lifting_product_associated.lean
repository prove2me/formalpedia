-- Prove2me | solution 1 for Formalism.MainNotions.LiftingTheory.lifting_product_associated
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T23:34:50.984061+00:00
-- url     : https://prove2.me/submissions/625af428-733f-4662-ba6d-37d63daf8933

import Mathlib
import Definitions.hex_1d.hex_35.Def_Formalism_WindowSums_PowerSeriesRelationList
import Definitions.hex_12.hex_3e.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCLower
import Definitions.hex_b1.hex_d1.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharp
import Definitions.hex_bf.hex_ea.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpOddUnitInvHolds
import Definitions.hex_ae.hex_c9.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpG
import Definitions.hex_3b.hex_37.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpOddG
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_06.hex_01.Def_Formalism_GaussValuationBounds_NokLemmaCVal
import Definitions.hex_f0.hex_b8.Def_Formalism_GaussValuationBounds_GaussValueContraction_ScaledPowMemSpanCeil
import Definitions.hex_49.hex_2d.Def_Formalism_WeaklyAdmissibleFiltrations_PhtGalois
import Definitions.hex_5f.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftingTheory
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Theorems.hex_79.hex_16.Thm_Formalism_MainNotions_LiftingTheory_v_zl
import Theorems.hex_3b.hex_46.Thm_Formalism_MainNotions_LiftingTheory_assoc_of_v
import Theorems.hex_4f.hex_cd.Thm_Formalism_MainNotions_LiftingTheory_gam_zl
import Theorems.hex_80.hex_0d.Thm_Formalism_MainNotions_LiftingTheory_partR_zpow
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_9b.hex_f8.Thm_Formalism_WindowSums_arc_ValProd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} {H : LocHW l P}
namespace Formalism.MainNotions.LiftingTheory
theorem _root_.solution {K : FinExt l} {s : ℕ} {LL : FinExt l} (h : Good K s LL) (J : Finset ℤ)
    (hJ : (0 : ℤ) ∉ J) :
    Associated (∏ j ∈ J, (1 - (((uγ (H.W K s LL h)) ^ (-j) : (↥(OL LL))ˣ) : ↥(OL LL))))
      (((l : ℕ) : ↥(OL LL)) ^ (J.card * s + ∑ j ∈ J, padicValInt l j)) := by
  obtain ⟨z, hz, hv⟩ := gam_zl (P := P) (H := H) h
  obtain ⟨hne, hval⟩ := (Formalism.WindowSums.arc_ValProd l z s h.1 h.2.1 hv).2 J hJ
  have hprod : (∏ j ∈ J, (1 - (((uγ (H.W K s LL h)) ^ (-j) : (↥(OL LL))ˣ) : ↥(OL LL)))) =
      algebraMap ℤ_[l] ↥(OL LL) (∏ j ∈ J, (1 - ((z ^ (-j) : ℤ_[l]ˣ) : ℤ_[l]))) := by
    rw [map_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [map_sub, map_one, partR_zpow h z hz]
  rw [hprod]
  apply assoc_of_v P LL
  rw [zl_map_O, v_zl P LL _ hne, hval]
end Formalism.MainNotions.LiftingTheory
