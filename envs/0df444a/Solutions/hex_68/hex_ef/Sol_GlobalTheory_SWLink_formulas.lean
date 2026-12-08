-- Prove2me | solution 1 for GlobalTheory.SWLink.formulas
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-08T02:43:38.914392+00:00
-- url     : https://prove2.me/submissions/fa5ea92b-5f7f-4aa8-876c-6c1268b10642

import Mathlib
import Definitions.hex_a5.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockMatrixTwoByTwoFinTranspose
import Definitions.hex_86.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzCoordinatesInInfiniteFamily
import Definitions.hex_f6.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviChartBlockDiagonalAdjointStatement
import Definitions.hex_22.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPtAnti
import Theorems.hex_e7.hex_4e.Thm_GlobalTheory_SWLink_exists_pt_anti
import Theorems.hex_e5.hex_90.Thm_GlobalTheory_SWLink_formula_lin
import Theorems.hex_19.hex_c1.Thm_GlobalTheory_SWLink_formula_levi
import Theorems.hex_81.hex_b5.Thm_GlobalTheory_SWLink_formula_unip
import Theorems.hex_c1.hex_ec.Thm_GlobalTheory_SWLink_formula_weyl
import Theorems.hex_ca.hex_c6.Thm_GlobalTheory_SWLink_levi_pair
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_79.hex_03.Thm_GlobalTheory_T_levi_chart_block_diagonal_adjoint
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Doubling GlobalTheory.MixModel GlobalTheory.SWLit
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (UA incM ratU)
open GlobalTheory.WeilM (Darboux symp schA thetaSum UG)
open GlobalTheory.SiegelFormula (coord)
open scoped GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SWLink
variable {D : D7} {n : ℕ} {V : HSp D} {ψ : AddChar (AF D.host.F) ℂ} {χ : (AE D)ˣ →* Circle} {θ : InfFam D}
  {μ : Measure (Mx D V.rank n)} {ω : StdUnn.G D n →* Module.End ℂ (schwartzA θ V.rank n)}
  {J : Matrix (Fin n) (Fin n) D.host.E} {J₂ : Matrix (Fin (n + n)) (Fin (n + n)) D.host.E}
  {T : GL (Fin (n + n)) D.host.E} {κ : UD D J₂ ≃* StdUnn.G D n} {ι : UD D (-V.gram) ≃ₜ* GA D V} {d : ℕ}
  {ε : Module.Basis (Fin d) D.host.F D.host.E} {co : Dbx V J₂ d}
  {om : UD D (-V.gram) × UD D J₂ →* Module.End ℂ ((Fin V.rank × Fin n × Fin d → AF D.host.F) → ℂ)}
set_option maxHeartbeats 4000000
namespace GlobalTheory.SWLink
theorem _root_.solution (hθ : IsInfFam θ) (hω : StdUnn.IsWeilSch ψ χ θ V μ ω) (hT : IsWittBasis D.sp.cm.sig J 1 T)
    (hG : T.1ᵀ * J₂ * T.1.map D.sp.cm.sig = StdUnn.Jst D n) (hκ : IsChartW T κ) (hι : IsConjV V ι) (hco : IsCoord V T ε co)
    [MeasurableSpace (Fin V.rank × Fin n × Fin d → AF D.host.F)] {μ' : Measure (Fin V.rank × Fin n × Fin d → AF D.host.F)}
    (hμ : ∀ f : (Fin V.rank × Fin n × Fin d → AF D.host.F) → ℂ, ∫ y, f y ∂μ' = ∫ x, f (coord ε x) ∂μ)
    (hom : IsTrans ε ι κ ω om) : IsWeilFormulas D.sp.cm.sig ψ χ T co μ' om := by
  refine ⟨hom.1, ?_, ?_, ?_, ?_⟩
  · intro h φ hφ u hu
    obtain ⟨x, rfl⟩ := exists_pt_anti hT hu
    exact formula_lin hθ hι hco hom h hφ x
  · rintro ⟨p, hs⟩ hp φ hφ u hu
    obtain ⟨x, rfl⟩ := exists_pt_anti hT hu
    obtain ⟨a, ha, h1, h2⟩ := levi_pair hT hκ hs hp
    rw [ha]
    exact formula_levi hθ hω hκ hco hom h1 h2 hφ x
  · intro b hb φ hφ u hu
    obtain ⟨x, rfl⟩ := exists_pt_anti hT hu
    obtain ⟨β, hβ⟩ := (GlobalTheory.T.levi_chart_block_diagonal_adjoint D n J₂ T κ hκ J hT).2 b hb
    exact formula_unip hθ hω hG hκ hco hom hβ hφ x
  · intro w hw
    refine ⟨1, 1, one_pos, one_pow _, fun φ hφ u hu => ?_⟩
    obtain ⟨x, rfl⟩ := exists_pt_anti hT hu
    exact formula_weyl hθ hω hκ hco hμ hom ((hκ w).trans hw) hφ x
end GlobalTheory.SWLink
