-- Prove2me | solution 1 for GlobalTheory.CoverModel.modelsAreCoverSeries
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:15:34.038685+00:00
-- url     : https://prove2.me/submissions/2b3220e8-12bf-4948-90ed-bbd09179eda1

import Mathlib
import Definitions.hex_ef.hex_be.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_BarMatrix
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_be.hex_b6.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsOfIsDSPar_d132f62b44ede5bc
import Definitions.hex_67.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DiscreteSeriesModelOfDualParameter
import Definitions.hex_43.hex_46.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLocalFockIntertwinerRealPlaceOfCoverContra
import Definitions.hex_3c.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiscreteSeriesHarishChandra
import Definitions.hex_27.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ModelsAreCoverSeries
import Theorems.hex_b5.hex_75.Thm_GlobalTheory_CoverModel_isDS_barRev
import Theorems.hex_ef.hex_39.Thm_GlobalTheory_CoverModel_isFormIso_plainMat
import Theorems.hex_05.hex_5a.Thm_GlobalTheory_CoverModel_isFormIso_barMat
import Theorems.hex_47.hex_74.Thm_GlobalTheory_CoverModel_bridge
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR.Links Formalism.IndefR.Mult Matrix MeasureTheory
open GlobalTheory.IndefiniteRowSideFullHecke.BarMatrix GlobalTheory.IndefiniteRowSideFullHecke.IsotypicSignedParameters GlobalTheory.RealPar GlobalTheory.ConjDS GlobalTheory.CoverDS GlobalTheory.Chain.RealIt.LocalFromCover
open scoped InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CoverModel
variable {p q n : ℕ}
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar}
namespace GlobalTheory.CoverModel
theorem _root_.solution (hD : GlobalTheory.Published.DiscreteSeriesCover) (hH : GlobalTheory.Published.HarishChandraModules) (D : D7) :
    ModelsAreCoverSeries D :=
  ⟨fun X _ _ M τ _ _ _ _ _ hS => bridge hD hH X M τ hS (s := RingHom.id ℂ) (fun _ => rfl)
      (fun g => g.map (starRingEnd ℂ)) (fun _ he => isFormIso_barMat he)
      (isDS_barRev (fun _ => rfl) (M.ds τ)) (LinearIsometryEquiv.refl ℂ _) fun _ _ _ => rfl,
    fun X _ _ M τ _ _ _ _ _ hS => bridge hD hH X M τ hS (s := starRingEnd ℂ) Complex.conj_ofReal
      (fun g => g) (fun _ he => isFormIso_plainMat he) ((conjModel M).ds τ) (cj (M.H τ)).symm fun _ _ _ => rfl⟩
end GlobalTheory.CoverModel
