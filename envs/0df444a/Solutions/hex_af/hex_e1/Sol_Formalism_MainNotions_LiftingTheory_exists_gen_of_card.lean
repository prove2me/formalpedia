-- Prove2me | solution 1 for Formalism.MainNotions.LiftingTheory.exists_gen_of_card
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T23:44:33.640394+00:00
-- url     : https://prove2.me/submissions/7b56b4b7-ed7b-41d4-a9af-8d4e15f937e6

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
import Theorems.hex_4f.hex_cd.Thm_Formalism_MainNotions_LiftingTheory_gam_zl
import Theorems.hex_92.hex_f8.Thm_Formalism_MainNotions_LiftingTheory_genPsi_spec
import Theorems.hex_5a.hex_89.Thm_Formalism_MainNotions_LiftingTheory_genPsi_inj
import Theorems.hex_49.hex_21.Thm_Formalism_MainNotions_LiftingTheory_gen_exists_abs
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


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
theorem _root_.solution {K : FinExt l} {s : ℕ} {LL : FinExt l} (h : Good K s LL) (hl : l ≠ 2)
    (hs : s = 1) (hcard : (H.W K s LL h).DelF.card = l - 1) :
    ∃ g : (H.W K s LL h).Gam, ∃ z : ℤ_[l]ˣ,
      algebraMap ℤ_[l] ↥(OL LL) (z : ℤ_[l]) =
        (((H.W K s LL h).χΓ g : (↥(OL LL))ˣ) : ↥(OL LL)) ∧ Formalism.RepresentationBoundsCohomology.N2.IsGen l z := by
  obtain ⟨zg, hzg, hzgv⟩ := gam_zl (P := P) (H := H) h
  have hz : genPsi (H := H) h (H.W K s LL h).gam = zg := by
    apply Units.ext
    apply zl_inj_O LL
    rw [genPsi_spec, hzg]
  obtain ⟨g, hg⟩ := gen_exists_abs hl (genPsi (H := H) h) (genPsi_inj (P := P) (H := H) h) (H.W K s LL h).DelF
    (H.W K s LL h).DelF_def hcard (H.W K s LL h).gam (by rw [hz, hzgv, hs])
  exact ⟨g, genPsi (H := H) h g, genPsi_spec h g, hg⟩
end Formalism.MainNotions.LiftingTheory
