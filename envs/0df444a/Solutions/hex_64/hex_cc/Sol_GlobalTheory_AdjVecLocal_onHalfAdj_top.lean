-- Prove2me | solution 1 for GlobalTheory.AdjVecLocal.onHalfAdj_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:34:10.445597+00:00
-- url     : https://prove2.me/submissions/2e20223e-4dd4-41ca-b408-fa065753c37d

import Mathlib
import Definitions.hex_a2.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrictedTensorBasePointNormSq
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
import Definitions.hex_55.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNonvanishingFiniteDatumDefiniteLift
import Definitions.hex_d7.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdempotentMulEqZeroOfOrthogonal
import Definitions.hex_79.hex_94.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitProjAdeleComponentChartProperties
import Definitions.hex_d8.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitIdempotentPrimeProjectionCorrespondence
import Definitions.hex_7a.hex_36.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DegreeOnePrimeReductionSplitPlaceDictionary
import Definitions.hex_63.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitIdempotentBaseFunctionIdentityStatement
import Definitions.hex_1a.hex_da.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaFunctionSplitProductDatumIsPureTensorStatement
import Definitions.hex_e5.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DefiniteThetaLiftLocalVector
import Theorems.hex_54.hex_0f.Thm_GlobalTheory_AdjVecLocal_int_of_phi_ne_zero
import Theorems.hex_c0.hex_64.Thm_GlobalTheory_AdjVecLocal_phi_top
import Theorems.hex_fa.hex_7d.Thm_GlobalTheory_AdjVecLocal_onHalfAdj_eq
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_67.hex_33.Thm_GlobalTheory_PlaceRed_red_dict
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting GlobalTheory.PlaceTensor
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open GlobalTheory GlobalTheory.AdjVecLocal
variable {D : D7}
variable (S T : HSp D) (βS : GL (Fin S.rank) (EAf D)) (βT : GL (Fin T.rank) (EAf D))
namespace GlobalTheory.AdjVecLocal
theorem _root_.solution {v : FinPl D} {φ : SplitProj D v} {e : AE D} (he : IsIdemOf φ e) {PP : Formalism.L2.DIV.Pl D.host.E}
    (hP : IsProjAt φ PP) {t : ℕ} (ht : T.rank + t = S.rank) (mu : (Fv D.host.F v)ˣ →* ℂˣ)
    (ξ : (Formalism.L2.DIV.kP PP)ˣ →* ℂˣ) (hmu : LiftsChar φ PP mu ξ) :
    onHalfAdj φ S T (frCo φ βS) (frCo φ βT) e (fun u => localNewformFunction v ⊤ 1 mu (rowsTB ht u)) =
      redFun S T βS βT (cA D e) PP (locQ ξ) := by
  obtain ⟨⟨r, -, h1, h2, h3⟩, -⟩ := GlobalTheory.PlaceRed.red_dict D v φ PP hP
  exact onHalfAdj_eq S T βS βT he PP r h3 _ _ (int_of_phi_ne_zero ht _ _ _)
    (phi_top r h1 ht mu ξ fun u b h hb => hmu u b ((h2 _ _).2 ⟨h, hb⟩))
end GlobalTheory.AdjVecLocal
