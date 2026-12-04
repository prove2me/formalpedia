-- Prove2me | solution 1 for GlobalTheory.HTW.RecS.Model.exists_lattices
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T18:05:24.37591+00:00
-- url     : https://prove2.me/submissions/9eec7cd6-7d05-4bce-aa01-726027f2018c

import Mathlib
import Definitions.hex_69.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThickLetterWordLatticeSurjectionHypotheses
import Definitions.hex_5e.hex_52.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsNeZeroMemJumpTypeTwo
import Definitions.hex_0d.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GoodCoefficientRingIntegersPadicFiniteExtension
import Definitions.hex_20.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChiCrysOfConstituent
import Definitions.hex_54.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeightRegularOfExt
import Definitions.hex_16.hex_ec.Def_Formalism_SharpRestriction_LevelLetterCocycles_EmbeddingTypes
import Definitions.hex_ed.hex_0e.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_LiftingConditionOfWindows
import Definitions.hex_fd.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ContinuousTwistedDualRhoO
import Theorems.hex_59.hex_0b.Thm_GlobalTheory_HTW_RecS_Model_stdLat_isMatRep
import Theorems.hex_a2.hex_05.Thm_GlobalTheory_HTW_RecS_Model_finrank_stdLat
import Theorems.hex_e7.hex_6b.Thm_GlobalTheory_HTW_RecS_Model_latId_onto
import Theorems.hex_96.hex_bd.Thm_GlobalTheory_HTW_RecS_Model_locC_mem_OL
import Theorems.hex_34.hex_37.Thm_GlobalTheory_HTW_RecS_Model_continuous_twistedDual_rhoO
import Theorems.hex_c8.hex_23.Thm_GlobalTheory_HTW_RecS_Model_isSubOfSums_T2O
import Theorems.hex_24.hex_9c.Thm_Formalism_MainNotions_N_locC_cont


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HTW GlobalTheory.HTW.RecS GlobalTheory.HTW.RecS.Model
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.FrobeniusOrbits Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions Formalism.MainNotions.N GlobalTheory.HTW.Rec GlobalTheory.HTW.RecS
namespace GlobalTheory.HTW.RecS.Model
theorem _root_.solution {D : D7} (i : D.nd.Loc) (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)))
    (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i)
    (w : HeightOneSpectrum (𝓞 D.host.E)) (hw : w ∈ placesOver D.host.E (D.nd.l i)) (Cx : TruncatedSeriesCountingIdentities.CoefExt D i w hw)
    (h : PtIn i r ρ π) :
    ∃ (T₁ T₂ : Lat (D.nbr i w hw).Kw Cx.LL) (F : LatHom T₁.L T₂.L),
      IsSubOfTwistedDualSums i r w hw Cx T₁ ∧ IsTwistedDualOfGaloisRep i ρ π w hw Cx T₂ ∧ F.Onto ∧ Module.finrank ↥Cx.LL.1 T₂.V = D.R.r := by
  let T := stdLat (TruncatedSeriesCountingIdentities.locC Cx (T2O D.nd i ρ π)) (locC_mem_OL i w hw Cx _)
    (fun v => locC_cont D i _ (continuous_twistedDual_rhoO i ρ π h.contρ) w hw Cx v)
  exact ⟨T, T, latId T, isSubOfSums_T2O i r ρ π w hw Cx h.dec, stdLat_isMatRep _ _ _, latId_onto T,
    finrank_stdLat _ _ _⟩
end GlobalTheory.HTW.RecS.Model
