-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Sl.ExtTrans.moveFrame_isFn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T23:24:59.36773+00:00
-- url     : https://prove2.me/submissions/136d48a8-7491-42da-b69a-a21623cf624c

import Mathlib
import Definitions.hex_8a.hex_fe.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsThetaMeanSquareNorm
import Definitions.hex_92.hex_de.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ZhangDimensionPushDownGrassmannianHeightBounds
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
import Definitions.hex_83.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PolarizedDataFieldExtensionStatement
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_85.hex_d7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ValAtLem
import Definitions.hex_49.hex_a5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_AnFrameB
import Definitions.hex_1e.hex_36.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_HolJetC
import Definitions.hex_30.hex_c4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniformBaseChange_PullGt
import Definitions.hex_b6.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SectionSupNormFieldExtension
import Theorems.hex_37.hex_8c.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermFun_exists_chart
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_19.hex_51.Thm_GlobalTheory_CompanionTheory_Ar_HodgeIP_isLB
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_21.hex_a8.Thm_GlobalTheory_CompanionTheory_Ar_SecTheta_exists_chart
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_4d.hex_99.Thm_GlobalTheory_LocalLift_exists_chart
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_df.hex_85.Thm_GlobalTheory_PullHermitian_exists_chart
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_2e.hex_b8.Thm_GlobalTheory_SymmetricSemicharacter_exists_chart
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_ea.hex_6f.Thm_P2M_GroundTheory_Heights__Heights_ArithVariety_exists_chart_5599c818fd08
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_e1.hex_76.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_top_le_iff_mem
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_9b.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_Out_WeightPf_exists_chart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights TensorProduct
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl GlobalTheory.CompanionTheory.Ar.Sl.ExtTrans
open ReciprocityTheory.ChartRestriction.G.DVR
variable {S S' : Scheme.{0}} {G : Over S} {G' : Over S'} [GrpObj G] [IsCommMonObj G] [GrpObj G'] [IsCommMonObj G']
  {f : S' ⟶ S} {F : G'.left ⟶ G.left} {P : RigLB G} {P' : RigLB G'} {w : LB.Iso P'.L (P.L.pull F)} {g : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Sl.ExtTrans
theorem _root_.solution (gp : IsGrpPullback G' G f F) (hw : PGen w)
    (hr : PMaps w (K := PUnit) (fun _ => eSec G') (fun _ => eSec G) (fun _ => 1) P'.rig P.rig f)
    {z' : Sp ℂ ⟶ S'} {z : Sp ℂ ⟶ S} (hz : z = z' ≫ f) (a' : ArchFrame P' z' g) {n : ℕ} {s : Out.H0 P.L n}
    {s' : Out.H0 P'.L n}
    (hs : ∀ (x : Sp ℂ ⟶ G'.left) (j : P.L.ι) (k : P'.L.ι), (x ≫ F) pt₀ ∈ P.L.U j → x pt₀ ∈ P'.L.U k →
      valF (x ≫ F) _ (s.f fun _ => j) = wv w x j k ^ n * valF x _ (s'.f fun _ => k)) (θ : (Fin g → ℂ) → ℂ) :
    (moveFrame gp hw hr hz a').IsFn s θ ↔ a'.IsFn s' θ := by
  have hp : ∀ v, (moveFrame gp hw hr hz a').pt v = a'.pt v ≫ F := fun v => (Category.assoc _ _ _).symm
  have hf : ∀ v j k, (a'.pt v ≫ F) pt₀ ∈ P.L.U j → a'.pt v pt₀ ∈ P'.L.U k →
      (moveFrame gp hw hr hz a').u.fr (fun _ => j) v = wv w (a'.pt v) j k * a'.u.fr (fun _ => k) v :=
    fun v j k hj hk => moveUnif_fr hw P.isLB P'.isLB a'.u hj hk
  constructor
  · intro h i v hi
    have hk : a'.pt v pt₀ ∈ P'.L.U i := (top_le_iff_mem _ _ pt₀).1 hi
    obtain ⟨j, hj⟩ := exists_chart P.isLB ((a'.pt v ≫ F) pt₀)
    have e₁ := h j v (by rw [hp]; exact (top_le_iff_mem _ _ pt₀).2 hj)
    rw [hf v j i hj hk, hp, hs _ j i hj hk] at e₁
    apply mul_left_cancel₀ (pow_ne_zero n (wv_ne w _ pt₀ hj hk))
    rw [e₁]
    ring
  · intro h j v hj
    rw [hp] at hj
    have hj' : (a'.pt v ≫ F) pt₀ ∈ P.L.U j := (top_le_iff_mem _ _ pt₀).1 hj
    obtain ⟨k, hk⟩ := exists_chart P'.isLB (a'.pt v pt₀)
    have e₁ := h k v ((top_le_iff_mem _ _ pt₀).2 hk)
    rw [hf v j k hj' hk, hp, hs _ j k hj' hk, e₁]
    ring
end GlobalTheory.CompanionTheory.Ar.Sl.ExtTrans
