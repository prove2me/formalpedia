-- Prove2me | solution 2 for GlobalTheory.CharDepth.ramOverZ_pos_place
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:13:09.089085+00:00
-- url     : https://prove2.me/submissions/7dbb7a7a-7d44-4c25-908c-bc730cc9cbd4

import Mathlib
import Definitions.hex_dc.hex_ba.Def_Development_AutomorphicArithmetic_CMTraceForms_Places
import Definitions.hex_f7.hex_50.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntegralChartDepthLeResidueCharTwoStatement
import Definitions.hex_40.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsIntegralChartIntegralFramedPoint
import Definitions.hex_63.hex_46.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_StarRingExtOfStar
import Definitions.hex_82.hex_6b.Def_Formalism_LocalToGlobal_ProjectiveLattices_CrudeVal
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_88.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ConnectionKillsSeries
import Definitions.hex_3e.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ValuationBoundAtResidueCharacteristic
import Theorems.hex_b3.hex_88.Thm_GlobalTheory_PlaceClosedField_ramOverZ_pos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF ReciprocityTheory.ChartRestriction.G.Pdiv.AvDefs
open GlobalTheory.CharDepth TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CharDepth
theorem _root_.solution {K : Type} [Field K] [NumberField K] (la : HeightOneSpectrum (𝓞 K)) :
    0 < ramOverZ la := by
  first
  | exact (GlobalTheory.PlaceClosedField.ramOverZ_pos la)
  | (intros; exact (GlobalTheory.PlaceClosedField.ramOverZ_pos la))
  | (apply GlobalTheory.PlaceClosedField.ramOverZ_pos <;> first | assumption | infer_instance)
