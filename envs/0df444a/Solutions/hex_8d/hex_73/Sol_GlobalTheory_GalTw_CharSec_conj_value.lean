-- Prove2me | solution 1 for GlobalTheory.GalTw.CharSec.conj_value
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T07:01:38.768713+00:00
-- url     : https://prove2.me/submissions/8f1cc9b2-eeef-4ebb-90c1-f8f7cc386983

import Mathlib
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_CoeSelfDualLatticeInFrameCoordinatesEq
import Definitions.hex_54.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_PermutesRefl
import Definitions.hex_57.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClassPins
import Definitions.hex_34.hex_08.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsRootNotMem
import Definitions.hex_ab.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsPermPeriodSpacesComplexAutStatement
import Definitions.hex_25.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AutConjTranslatesDetCharacterMarkingsStatement
import Definitions.hex_0c.hex_04.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_WeightZeroSectionValueConjPointStatement
import Definitions.hex_e8.hex_96.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ConjugateSectionValuesSemilinearStatement
import Definitions.hex_e2.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsRingEquivComplexCompEq
import Definitions.hex_f4.hex_23.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsFiniteAdelicElementMarkingComponent
import Definitions.hex_22.hex_db.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_RelabelEmbeddingsGoodBijectiveConjCompat
import Definitions.hex_d7.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_EqZeroOfForallAlgHom
import Definitions.hex_19.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_SecEqZeroOfComplex
import Theorems.hex_82.hex_fe.Thm_GlobalTheory_T_weightZeroSection_value_conj_point

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GalTw GlobalTheory.GalTw.CharSec
open AlgebraicGeometry CategoryTheory NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
theorem solution (σ σ' : c.F →+* ℂ) (τ : ℂ ≃+* ℂ) (hσ : σ' = (τ : ℂ →+* ℂ).comp σ) {f : Rul Xo c}
    (hf : f ∈ sec Xo c 0 0) (y : FrPt Xo c (CAt σ)) (y' : FrPt Xo c (CAt σ'))
    (h : y'.x = spMap (τ : ℂ →+* ℂ) ≫ y.x) : toC (evR Xo c f y') = τ (toC (evR Xo c f y)) := by
  subst hσ
  exact GlobalTheory.T.weightZeroSection_value_conj_point E H Dw l Xo c σ τ f hf y y' h
