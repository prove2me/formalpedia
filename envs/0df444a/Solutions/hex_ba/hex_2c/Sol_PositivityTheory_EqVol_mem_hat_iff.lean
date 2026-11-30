-- Prove2me | solution 1 for PositivityTheory.EqVol.mem_hat_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:33:26.388295+00:00
-- url     : https://prove2.me/submissions/e04ed99a-2ba8-4d6a-9e92-d2bf1f4b984c

import Definitions.hex_5b.hex_2a.Def_GroundTheory_HeightsAndTheta_Heights_StrongApproximation_Assembly
import Definitions.hex_9b.hex_32.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_ExistsDualBasis
import Definitions.hex_b4.hex_39.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_CptLact
import Definitions.hex_6d.hex_07.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_LocalToAdelic
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_bc.hex_05.Thm_GroundTheory_Automorphic_conj_conj
import Theorems.hex_00.hex_9b.Thm_GroundTheory_Global_IdeleGroup_coe_finiteEmbedding
import Theorems.hex_16.hex_4a.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj
import Theorems.hex_04.hex_92.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj_diagonal
import Theorems.hex_4e.hex_63.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteEmbedding
import Theorems.hex_f3.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj
import Theorems.hex_cb.hex_99.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj_diagonal
import Theorems.hex_a4.hex_30.Thm_GroundTheory_Global_IdeleGroup_finiteAdeleSingle_apply_self
import Theorems.hex_01.hex_52.Thm_GroundTheory_Global_IdeleGroup_finiteProj_finiteEmbedding
import Theorems.hex_75.hex_53.Thm_GroundTheory_Global_IdeleGroup_finiteUnitsEquiv_apply
import Theorems.hex_c6.hex_e8.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_infiniteEmbedding
import Theorems.hex_df.hex_db.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_fst
import Theorems.hex_13.hex_87.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_snd
import Theorems.hex_58.hex_1c.Thm_GroundTheory_Global_RestrictedProduct_continuousUnitsEquiv_apply
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
import Theorems.hex_ee.hex_ca.Thm_PositivityTheory_EqVol_coordR_add
import Theorems.hex_68.hex_20.Thm_PositivityTheory_EqVol_coordR_tmul
import Theorems.hex_9b.hex_98.Thm_PositivityTheory_EqVol_coordR_zero
import Theorems.hex_18.hex_be.Thm_PositivityTheory_EqVol_eq_sum_coordR
import Theorems.hex_be.hex_92.Thm_PositivityTheory_EqVol_exists_dualBasis
import Theorems.hex_26.hex_d2.Thm_PositivityTheory_EqVol_map_coordR
import Theorems.hex_48.hex_0a.Thm_PositivityTheory_EqVol_pi_induction
import Theorems.hex_14.hex_06.Thm_PositivityTheory_EqVol_tmul_mem_hat
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem
import Theorems.hex_39.hex_82.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_V_zero_app
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_f4.hex_00.Thm_ReciprocityTheory_L2DbarEstimates_CkR_add
import Theorems.hex_b2.hex_8b.Thm_ReciprocityTheory_L2DbarEstimates_Ck_add
import Theorems.hex_ce.hex_c1.Thm_ReciprocityTheory_L2DbarEstimates_Holo_add
import Theorems.hex_39.hex_ee.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_add
import Theorems.hex_a1.hex_05.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_add
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] GroundTheory.Automorphic.conj_conj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteAdeleSingle_apply_self
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_snd
attribute [local simp] GroundTheory.Global.RestrictedProduct.continuousUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk
attribute [local simp] ReciprocityTheory.ChartRestriction.G.AR.Up.IW.V_zero_app
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero



set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.EqVol
open Matrix NumberField MeasureTheory GlobalTheory.CompanionTheory.Ar.Cmp ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up
  ReciprocityTheory.L2DbarEstimates
open IsDedekindDomain
open scoped TensorProduct
namespace PositivityTheory.EqVol
theorem _root_.solution {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} {Λ : Submodule (𝓞 E) (Fin r → E)}
    (hΛ : IsLat Λ) (y : Fin r → Adf (maximalRealSubfield E) E) :
    y ∈ hatLat (maximalRealSubfield E) Λ.toAddSubgroup ↔
      ∀ v, (fun i => GroundTheory.Heights₂.Heights.StrongApprox.compAt E v (y i)) ∈ GlobalTheory.SelfDualGenus.locLattice v Λ := by
  constructor
  · intro hy v
    induction hy using AddSubgroup.closure_induction with
    | mem y hy =>
      obtain ⟨b, hb, x, hx, rfl⟩ := hy
      have := (GlobalTheory.SelfDualGenus.locLattice v Λ).smul_mem ⟨b v, hb v⟩ (Submodule.subset_span ⟨x, hx, rfl⟩)
      convert this using 1
      funext i
      show b v ⊗ₜ x i = b v • ((1 : v.adicCompletion (maximalRealSubfield E)) ⊗ₜ[maximalRealSubfield E] x i)
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    | zero => simp only [Pi.zero_apply, map_zero]; exact (GlobalTheory.SelfDualGenus.locLattice v Λ).zero_mem
    | add x y _ _ hx hy => simp only [Pi.add_apply, map_add]; exact (GlobalTheory.SelfDualGenus.locLattice v Λ).add_mem hx hy
    | neg x _ hx => simp only [Pi.neg_apply, map_neg]; exact (GlobalTheory.SelfDualGenus.locLattice v Λ).neg_mem hx
  · intro h
    obtain ⟨k, z, l, hz, hl, e⟩ := exists_dualBasis (F := maximalRealSubfield E) hΛ
    rw [eq_sum_coordR e y]
    refine AddSubgroup.sum_mem _ fun j _ => tmul_mem_hat (fun v => ?_) (hz j)
    have h1 := map_coordR (l j) (GroundTheory.Heights₂.Heights.StrongApprox.evalAt (maximalRealSubfield E) v) y
    show GroundTheory.Heights₂.Heights.StrongApprox.evalAt (maximalRealSubfield E) v _ ∈ _
    rw [h1]
    have key : ∀ w ∈ GlobalTheory.SelfDualGenus.locLattice v Λ,
        coordR (l j) (v.adicCompletion (maximalRealSubfield E)) w ∈ v.adicCompletionIntegers _ := by
      intro w hw
      induction hw using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨x, hx, rfl⟩ := hw
        obtain ⟨o, ho⟩ := hl j x hx
        have : coordR (l j) (v.adicCompletion (maximalRealSubfield E)) (fun i => GlobalTheory.SelfDualGenus.locEmb v (x i)) =
            l j x • 1 := coordR_tmul _ 1 x
        rw [this, ho, ← Algebra.algebraMap_eq_smul_one]
        exact HeightOneSpectrum.coe_algebraMap_mem _ _ v o
      | zero => rw [coordR_zero]; exact zero_mem _
      | add x y _ _ hx hy => rw [coordR_add]; exact add_mem hx hy
      | smul a x _ hx =>
        have : ∀ (a : v.adicCompletion (maximalRealSubfield E)) x,
            coordR (l j) (v.adicCompletion (maximalRealSubfield E)) (a • x) = a * coordR (l j) _ x := by
          intro a x
          induction x using pi_induction with
          | h0 => simp [coordR_zero]
          | h1 b x =>
            have : (a • fun i => b ⊗ₜ[maximalRealSubfield E] x i) = fun i => (a * b) ⊗ₜ[maximalRealSubfield E] x i := rfl
            rw [this, coordR_tmul, coordR_tmul, mul_smul_comm]
          | h2 x y hx hy => rw [smul_add, coordR_add, coordR_add, hx, hy, mul_add]
        have e2 := this a x
        exact (show coordR (l j) _ (a • x) = _ from e2) ▸ mul_mem a.2 hx
    exact key _ (h v)
end PositivityTheory.EqVol
