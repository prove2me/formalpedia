-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.UnipotentNormalizer.map_vec_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T20:48:19.435061+00:00
-- url     : https://prove2.me/submissions/2d278018-ae95-426b-9fb1-91d3b6d586cd

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_9f.hex_00.Def_GroundTheory_GlobalFields_TateThesis_AdeleScaling
import Definitions.hex_a9.hex_7d.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CountingPairs
import Definitions.hex_ff.hex_33.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralVecSmul
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_c4.hex_d3.Thm_GroundTheory_Global_map_smul_adeleMeasure
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DiscSpec PositivityTheory.jumpWindows PositivityTheory.RgJS PositivityTheory.AdelicQuotientData
open GroundTheory.Automorphic GroundTheory.Automorphic.FourierWhittaker GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.Spherical
open scoped ENNReal ComplexConjugate
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnipotentNormalizer
variable {E : Type} [Field E] [NumberField E] {k : ℕ}
namespace GlobalTheory.CompanionTheory.UnipotentNormalizer
theorem _root_.solution {ι : Type} [Fintype ι] (a : ι → (Ad E)ˣ) :
    (vecMeasure E ι).map (fun x p => a p • x p) =
      (∏ p, ENNReal.ofReal ((GroundTheory.Global.IdeleGroup.ideleModule E (a p) : ℝ))⁻¹) • vecMeasure E ι := by
  classical
  let c : ι → NNReal := fun p => Real.toNNReal ((GroundTheory.Global.IdeleGroup.ideleModule E (a p) : ℝ))⁻¹
  have hm : ∀ p, (GroundTheory.Global.adeleMeasure E).map (fun x => a p • x) = c p • GroundTheory.Global.adeleMeasure E := fun p => by
    rw [GroundTheory.Global.map_smul_adeleMeasure]; rfl
  have : ∀ p, SigmaFinite ((GroundTheory.Global.adeleMeasure E).map (fun x => a p • x)) := fun p => by
    rw [hm]; infer_instance
  have hmeas : ∀ p, Measurable (fun x : Ad E => a p • x) := fun p =>
    (show Continuous fun x : Ad E => (a p : Ad E) * x from continuous_const_mul _).measurable
  have h := Measure.pi_map_pi (μ := fun _ : ι => GroundTheory.Global.adeleMeasure E) (f := fun p x => a p • x)
    (fun p => (hmeas p).aemeasurable)
  rw [vecMeasure, h]
  simp_rw [hm]
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.smul_apply, Measure.pi_pi, smul_eq_mul, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [Measure.smul_apply]
  rfl
end GlobalTheory.CompanionTheory.UnipotentNormalizer
