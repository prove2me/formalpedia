-- Prove2me | solution 1 for GlobalTheory.AdjVecLocal.phi_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:27:56.816558+00:00
-- url     : https://prove2.me/submissions/370a90d5-0a9e-4d88-b372-b3bc199535ae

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
import Theorems.hex_30.hex_81.Thm_GlobalTheory_AdjVecLocal_topL_eq_upper
import Theorems.hex_a7.hex_2e.Thm_GlobalTheory_AdjVecLocal_phi_pos
import Theorems.hex_be.hex_d4.Thm_GlobalTheory_AdjVecLocal_phi_neg
import Theorems.hex_a4.hex_ec.Thm_GlobalTheory_AdjVecLocal_isUnit_of_red
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_c9.hex_e8.Thm_GlobalTheory_IsSymplecticBasisOfType_isUnit
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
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
variable {v : FinPl D} {k : Type} [CommRing k] {n a t : ℕ}
variable (r : v.adicCompletionIntegers D.host.F →+* k)
  (hr : ∀ x : v.adicCompletionIntegers D.host.F, r x = 0 ↔ Valued.v (x : Fv D.host.F v) < 1)
include hr
open Classical
namespace GlobalTheory.AdjVecLocal
theorem _root_.solution (ht : a + t = n) (mu : (Fv D.host.F v)ˣ →* ℂˣ) (ξ : kˣ →* ℂˣ)
    (hmu : ∀ (u : (Fv D.host.F v)ˣ) (b : kˣ) (h : (u : Fv D.host.F v) ∈ v.adicCompletionIntegers D.host.F),
      r ⟨u, h⟩ = b → mu u = ξ b)
    (y : Matrix (Fin n) (Fin a) (v.adicCompletionIntegers D.host.F)) :
    localNewformFunction v ⊤ 1 mu (rowsTB ht (y.map (algebraMap _ (Fv D.host.F v)))) =
      if h : LowZero a (y.map r) ∧ IsUnit (topL a (y.map r)).det then ((ξ h.2.unit : ℂˣ) : ℂ) ^ (-1 : ℤ) else 0 := by
  have e : (topL a (y.map r)).det = r (upper ht y).det := by
    rw [RingHom.map_det, topL_eq_upper ht]; rfl
  split_ifs with h
  · have hu : IsUnit (upper ht y) := (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_of_red r hr (e ▸ h.2))
    have key : ∀ (w : (v.adicCompletionIntegers D.host.F)ˣ) (b : kˣ), r w = b →
        mu (Units.map (algebraMap (v.adicCompletionIntegers D.host.F) (Fv D.host.F v)).toMonoidHom w) = ξ b :=
      fun w b hw => hmu _ b (Subtype.property w.val) hw
    rw [phi_pos r hr ht _ mu y hu.unit (Subgroup.mem_top _) hu.unit_spec h.1, _root_.zpow_neg_one, key _ h.2.unit]
    rw [Matrix.GeneralLinearGroup.val_det_apply, hu.unit_spec, IsUnit.unit_spec, e]
  · refine phi_neg r hr ht _ mu y fun ⟨h1, g, _, h2⟩ => h ⟨h1, ?_⟩
    rw [e, ← h2]
    exact ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit).map r
end GlobalTheory.AdjVecLocal
