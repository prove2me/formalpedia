-- Prove2me | solution 1 for GlobalTheory.LocM.Diag.isDiag_diagCl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-11T05:01:48.796896+00:00
-- url     : https://prove2.me/submissions/25426b38-74fe-4486-b4ee-4098acdde2af

import Mathlib
import Definitions.hex_e8.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MultiplicationLatticeSecond
import Definitions.hex_79.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsTrans
import Definitions.hex_3e.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFrameBaseChangeRingHom
import Definitions.hex_64.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsIsoOfIsProperOfExistsUniqueFieldPointOfIsInteg
import Definitions.hex_32.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNormalisedGraphClosure
import Definitions.hex_da.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPullbackOfNormalFlatProj
import Definitions.hex_70.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsLiftOfRangeSubset
import Definitions.hex_fd.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_GenericPartDenseProOpen
import Definitions.hex_71.hex_31.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsIsoOfDensePartOfIsIntegral
import Definitions.hex_b1.hex_72.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsJoinNormalProjectiveModels
import Definitions.hex_21.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CorrespondenceDiagonal
import Theorems.hex_b9.hex_54.Thm_GlobalTheory_LocM_Diag_normal
import Theorems.hex_0e.hex_94.Thm_GlobalTheory_LocM_Diag_natImg_refl
import Theorems.hex_c3.hex_ba.Thm_GlobalTheory_LocM_Diag_exists_natMap
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_81.hex_4b.Thm_GlobalTheory_AbLaw_SecOnR_flat
import Theorems.hex_71.hex_f6.Thm_GlobalTheory_AbLaw_SecOn_flat
import Theorems.hex_03.hex_77.Thm_GlobalTheory_Descent_flat
import Theorems.hex_e5.hex_80.Thm_GlobalTheory_GraphClosure_exists_normalised_graph_closure
import Theorems.hex_87.hex_fc.Thm_GlobalTheory_LocDerExt_cover
import Theorems.hex_2b.hex_ac.Thm_GlobalTheory_LocM_Recode_exists_model_of_modification
import Theorems.hex_78.hex_89.Thm_GlobalTheory_LocM_isDiscreteValuationRing_V
import Theorems.hex_93.hex_95.Thm_GlobalTheory_QBox_SV_prod
import Theorems.hex_3a.hex_45.Thm_GlobalTheory_Retract_flat
import Theorems.hex_cf.hex_87.Thm_GlobalTheory_Serre_IsTensor_flat
import Theorems.hex_ac.hex_b8.Thm_GlobalTheory_UT_PhiOrder_Rep_prod
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_97.hex_da.Thm_GlobalTheory_ZV_CoordEmbed_cover
import Theorems.hex_b5.hex_ec.Thm_GlobalTheory_ZV_SegreSquare_cover
import Theorems.hex_15.hex_08.Thm_ReciprocityTheory_AnForm_R_WData_cover
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts GlobalTheory.ShFam GlobalTheory.LocM
open GlobalTheory GlobalTheory.LocM GlobalTheory.LocM.Diag
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W} {i₀ : Idx H p}
variable {Z₁ Z₂ : Mdl Y i₀} {τ : (Y Z₁.i).X ⟶ (Y Z₂.i).X} (mu : SABMap (Y Z₁.i).t (Y Z₂.i).t τ)
variable (hc : GlobalTheory.LocM.Corr Z₁ Z₂) {b : Z₂.i.c.V W →+* Z₁.i.c.V W} (hb : IsIncl b)
  (hτ : τ ≫ (Y Z₂.i).s = (Y Z₁.i).s ≫ spMap b)
variable {r : (Xo Z₁.i.l).XF Z₁.i.c ⟶ (Xo Z₂.i.l).XF Z₂.i.c} (hr : (Y Z₁.i).j ≫ τ = r ≫ (Y Z₂.i).j)
namespace GlobalTheory.LocM.Diag
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (Xo : ∀ l : Level H, Moduli Dw l) (p : ℕ) (W : ValuationSubring ℂ), p.Prime → (p : ℂ) ∈ W.nonunits → ∀ (Y : LocalSystem Xo p W) (i₀ : Idx H p), N2 Y → ∀ Z₁ Z₂ : Mdl Y i₀, GlobalTheory.LocM.Corr Z₁ Z₂ → IsDiag Z₁ Z₂ (diagCl Z₁ Z₂) := by
  intro E _ _ _ H Dw Xo p W hp hW Y i₀ h2 Z₁ Z₂ hc
  have hex : ∃ Z', IsDiag Z₁ Z₂ Z' := by
    let U : Z₁.X.Opens := ⨆ a, (Z₁.U a).1
    have hU : (U : Set Z₁.X) = Z₁.opn := by
      rw [← Z₁.cover]; exact TopologicalSpace.Opens.coe_iSup _
    obtain ⟨b, g, hg, hn⟩ := exists_natMap hp hW h2 hc U hU
    have := isDiscreteValuationRing_V Z₁.i.c W hp hW
    obtain ⟨X', f₁, f₂, j, h1, h2, h3, h4, h5, h6, h7⟩ := GlobalTheory.GraphClosure.exists_normalised_graph_closure _ _ b _ _ Z₁.s Z₂.s U g
      ⟨_, _, inferInstance, rfl⟩ ⟨_, _, inferInstance, rfl⟩ (normal Z₁) Z₁.flat hg
    obtain ⟨Z', e, e1, e2, hm⟩ := GlobalTheory.LocM.Recode.exists_model_of_modification E H Dw Xo p W Y i₀ Z₁ X' f₁ U j hU h1 h2 h3 h4 h5
    refine ⟨Z', e1, e2, e.hom ≫ f₁, e.hom ≫ f₂,
      hm Z₁ f₁ ⟨⟨dvd_rfl, le_rfl, dvd_rfl⟩, le_rfl, fun _ => subset_rfl⟩ fun k _ w => ?_,
      hm Z₂ f₂ hc fun k _ w => h6 ▸ hn k w, ?_⟩
    · rw [h4.w, Category.id_comp]
      refine natImg_refl Z₁ _ ?_
      rintro _ ⟨x, rfl⟩
      rw [← hU]
      exact (w x).2
    · rw [← prod.comp_lift]
      infer_instance
  rw [diagCl, dif_pos hex]
  exact hex.choose_spec
end GlobalTheory.LocM.Diag
