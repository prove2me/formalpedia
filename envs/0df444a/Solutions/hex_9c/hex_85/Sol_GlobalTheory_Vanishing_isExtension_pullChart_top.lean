-- Prove2me | solution 1 for GlobalTheory.Vanishing.isExtension_pullChart_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T09:31:46.795615+00:00
-- url     : https://prove2.me/submissions/236decc5-69b7-444f-9b2e-67923ca0218e

import Mathlib
import Definitions.hex_82.hex_28.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecondCountableTopologyOfIsProjOver
import Definitions.hex_ab.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiRegularAlongOfEtale
import Definitions.hex_b3.hex_23.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LinearIndependentBasisCoords
import Definitions.hex_a6.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndepBaseChange
import Definitions.hex_68.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyHomologyEquiv
import Definitions.hex_a0.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LinearIndependentPullChart
import Theorems.hex_6c.hex_d1.Thm_GlobalTheory_Vanishing_finite_top
import Theorems.hex_17.hex_23.Thm_GlobalTheory_Vanishing_linearIndependent_pullChart
import Theorems.hex_99.hex_6a.Thm_GlobalTheory_FieldChangeInter_hdim_pull
import Theorems.hex_31.hex_e5.Thm_GlobalTheory_Vanishing_H0_finrank_top
import Theorems.hex_da.hex_53.Thm_GlobalTheory_Vanishing_VanishesTo_pullChart
import Theorems.hex_68.hex_fa.Thm_GlobalTheory_lbIso_of_chartPull
import Theorems.hex_57.hex_43.Thm_GlobalTheory_lineBundleGlobalSectionsDim_congr_picardClass
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e7.hex_d0.Thm_P2M_UpperTheory_Reformulated_B_Qe3b_measurePreserving_swapPi__572dad87e320
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_f3.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isProper_str
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_a9.hex_70.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Vanishing
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX isPushout_sections)
open GlobalTheory.LB GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.HermTools GlobalTheory.Points
open H0
open scoped ComplexOrder
variable {Y T : Scheme.{0}}
variable {k E : Type} [Field k] [Field E] {p : Y ⟶ Sp k} {B : LB Y} {O O' : Y.Opens}
variable [Algebra k E] {q : T ⟶ Sp E} {r : T ⟶ Y} (H : IsPullback r q p (spMap (algebraMap k E)))
  {B' : LB T} (hB : B.IsLB) (hB' : B'.IsLB) (a : ChartPull B' B r) {W : T.Opens}
include hB hB'
namespace GlobalTheory.Vanishing
theorem _root_.solution (hp : IsProjOver p) (hq : IsProjOver q) :
    IsExtension (pullChart (O := ⊤) (W := ⊤) a H.w le_top) := by
  refine ⟨fun _ _ => linearIndependent_pullChart H hB hB' a _ le_top, ?_⟩
  have := finite_top hp hB
  have := finite_top hq hB'
  have : IsProper p := by
    obtain ⟨N, i, hi, e⟩ := hp
    have := isProper_str k N
    rw [← e]
    infer_instance
  have e : Module.finrank E (H0 q B' ⊤) = Module.finrank k (H0 p B ⊤) := by
    letI := algebraΓOfHom q
    rw [H0.finrank_top, H0.finrank_top, lineBundleGlobalSectionsDim_congr_picardClass hB' (LB.isLB_pull hB r) ((cls_eq_iff _ _).2 (lbIso_of_chartPull
      ⟨fun i _ => a.idx i, fun i _ hz => mem_pull.2 (a.le i hz), fun z i j hi hj => (a.g z i j hi hj).trans ?_⟩
      (LB.isLB_pull hB r)))]
    · exact FieldChangeInter.hdim_pull H hB 0
    · exact ((GlobalTheory.chartPullPull B r).g z (fun _ => a.idx i) (fun _ => a.idx j) (mem_pull.2 (a.le i hi))
        (mem_pull.2 (a.le j hj))).symm
  refine top_le_iff.1 (((linearIndependent_pullChart (W := ⊤) H hB hB' a le_top le_top
    (Module.finBasis k (H0 p B ⊤)).linearIndependent).span_eq_top_of_card_eq_finrank'
      ((Fintype.card_fin _).trans e.symm)).ge.trans (Submodule.span_mono ?_))
  rintro _ ⟨i, rfl⟩
  exact ⟨_, rfl⟩
end GlobalTheory.Vanishing
