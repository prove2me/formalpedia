-- Prove2me | solution 1 for GlobalTheory.LevelTied.tie_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:49:45.568504+00:00
-- url     : https://prove2.me/submissions/5bf09073-b117-498e-a0d0-4da1a63caae9

import Mathlib
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsBaseClassLevelAdapted
import Definitions.hex_5a.hex_48.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspFree
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_73.hex_b3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_AnChartAsm
import Definitions.hex_7e.hex_13.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_CmHostUnitAddConjEqOne
import Definitions.hex_59.hex_50.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_HalvesFreeAndAdjoint
import Definitions.hex_78.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_GeneralLinearGroupCharEqOneOfDetEqOne
import Definitions.hex_a5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties
import Definitions.hex_79.hex_42.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsClassicalLevelDataCoverSelfDual
import Theorems.hex_05.hex_ae.Thm_GlobalTheory_LevelTied_cop_iff_isUnit
import Theorems.hex_4b.hex_62.Thm_GlobalTheory_LevelTied_exists_matrix
import Theorems.hex_2d.hex_00.Thm_GlobalTheory_LevelTied_cong_mono
import Theorems.hex_84.hex_cb.Thm_GlobalTheory_LevelTied_cong_glue
import Theorems.hex_9e.hex_8f.Thm_P2M_GlobalTheory_LevelTied_cong_coeff__33fbac8a06c3
import Theorems.hex_48.hex_a4.Thm_GlobalTheory_LevelTied_mem_of_cong
import Theorems.hex_94.hex_e2.Thm_GlobalTheory_LevelTied_mk_comb
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_a5.hex_cc.Thm_GlobalTheory_SW_Lev_cong_sum
import Theorems.hex_c5.hex_0b.Thm_GlobalTheory_SW_Lev_cong_symm
import Theorems.hex_f8.hex_c9.Thm_GlobalTheory_SW_Lev_cong_trans
import Theorems.hex_85.hex_50.Thm_GlobalTheory_SW_Lev_smul_map_mem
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
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_3e.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_TCPf_IsTayF_eq
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict
open GlobalTheory GlobalTheory.LevelTied
open GlobalTheory.SW.Lev GlobalTheory.HalfPairing
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} {X : Data E r}
variable {La : Type} [AddCommGroup La] [Module (𝓞 E) La]
namespace GlobalTheory.LevelTied
theorem _root_.solution (D : SW.Level X) {𝔐 J : Ideal (𝓞 E)} (hprod : D.𝔪 = 𝔐 * J) (hcop : IsCoprime 𝔐 J)
    (hgrp : ∀ k : GL (Fin r) (𝓞 E ⧸ D.𝔪), (∀ i j, ∃ a ∈ 𝔐,
      (k : Matrix (Fin r) (Fin r) (𝓞 E ⧸ D.𝔪)) i j - (1 : Matrix (Fin r) (Fin r) (𝓞 E ⧸ D.𝔪)) i j =
        Ideal.Quotient.mk D.𝔪 a) → k ∈ D.J)
    (e : (La ⧸ (J • ⊤ : Submodule (𝓞 E) La)) ≃ₗ[𝓞 E] (Fin r → 𝓞 E ⧸ J))
    (f : (Fin r → La ⧸ (J • ⊤ : Submodule (𝓞 E) La)) → ℂ)
    (hf0 : ∀ x, f x ≠ 0 → Submodule.span (𝓞 E) (Set.range x) = ⊤)
    (hf1 : ∀ z, Submodule.span (𝓞 E) (Set.range z) = ⊤ → ‖f z‖ = 1)
    (hf2 : ∀ z, Submodule.span (𝓞 E) (Set.range z) = ⊤ → ∀ (k : D.J) (a : Matrix (Fin r) (Fin r) (𝓞 E)),
      a.map (Ideal.Quotient.mk D.𝔪) = (k : GL (Fin r) (𝓞 E ⧸ D.𝔪)) →
        f (fun i => ∑ j, a j i • z j) = f z * (D.lam k : ℂˣ))
    {L : Lt E r} (hLl : L ∈ D.lats) (δ : La →ₗ[𝓞 E] (Fin r → E)) (hδ : ∀ a, δ a ∈ L)
    (hL : L ≤ LinearMap.range δ ⊔ J • L) {n : ℕ} (hn : r ≤ n) :
    ∃ t : ℂ, ‖t‖ = 1 ∧ ∀ (xs : Fin r → La) (y : Matrix (Fin n) (Fin r) E),
      (∀ i : Fin r, Cong X J (y (Fin.castLE hn i)) (δ (xs i)) ∧ Cong X 𝔐 (y (Fin.castLE hn i)) (D.β i)) →
      (∀ k : Fin n, r ≤ (k : ℕ) → Cong X 𝔐 (y k) 0) →
      f (fun b => Submodule.Quotient.mk (xs b)) = t * datF D 𝔐 hn y := by
  have hle : D.𝔪 ≤ J := hprod ▸ Ideal.mul_le_right
  have hJ : J ≠ ⊥ := fun h => D.ne_bot (le_bot_iff.1 (h ▸ hle))
  obtain ⟨-, s, hs, h1, h2⟩ := hLl
  have hs' : IsCoprime (Ideal.span {s}) J := (hprod ▸ hs.of_mul_right_left).of_mul_right_right
  have inj := fun a b => mem_of_cong (a := a) (b := b) hJ e hs' h1 h2 δ hδ hL
  obtain ⟨c, m, hm, ec⟩ := cop_iff.1 hs'
  have hz : ∀ i, ∃ z, Cong X J (δ z) (D.β i) := fun i => by
    obtain ⟨_, ⟨a, rfl⟩, w, hw, hvw⟩ := Submodule.mem_sup.1 (hL (h2 _ (D.β_mem i)))
    refine ⟨c • a, s, hs', ?_⟩
    have hw' : s • w ∈ J • X.Λ := smul_map_mem LinearMap.id h1 hw
    have : s • (δ (c • a) - D.β i) = -(c • s • w) - s • m • D.β i := by
      rw [map_smul, eq_sub_of_add_eq hvw]
      have : s • D.β i = s • (c * s + m) • D.β i := by rw [ec, one_smul]
      linear_combination (norm := module) -this
    rw [this]
    exact sub_mem (neg_mem (Submodule.smul_mem _ _ hw'))
      (Submodule.smul_mem _ _ (Submodule.smul_mem_smul hm (D.β_mem i)))
  choose z hz using hz
  have hcomb : ∀ a : Fin r → 𝓞 E, Cong X J (δ (∑ j, a j • z j)) (∑ j, a j • D.β j) := fun a => by
    simpa only [map_sum, map_smul] using cong_sum hz a
  have hsp : Submodule.span (𝓞 E) (Set.range fun i =>
      (Submodule.Quotient.mk (z i) : La ⧸ (J • ⊤ : Submodule (𝓞 E) La))) = ⊤ := by
    refine eq_top_iff.2 fun q _ => ?_
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨u, hu, w, hw, huw⟩ := Submodule.mem_sup.1 (D.β_span (X.Λ.smul_mem c (h1 _ (hδ a))))
    obtain ⟨b, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun (𝓞 E)).1 hu
    have h3 : Cong X J (δ a) (∑ j, b j • D.β j) := by
      refine ⟨s, hs', ?_⟩
      have : s • (δ a - ∑ j, b j • D.β j) = m • s • δ a + s • w := by
        rw [eq_sub_of_add_eq huw]
        have : s • δ a = s • (c * s + m) • δ a := by rw [ec, one_smul]
        linear_combination (norm := module) this
      rw [this]
      exact add_mem (Submodule.smul_mem_smul hm (h1 _ (hδ a)))
        (Submodule.smul_mem _ _ (Submodule.smul_mono_left hle hw))
    rw [inj _ _ (cong_trans h3 (cong_symm (hcomb b))), mk_comb]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  refine ⟨_, hf1 _ hsp, fun xs y hy hy' => ?_⟩
  unfold datF
  split_ifs with h
  · obtain ⟨a, ha, hr⟩ := h.1.choose_spec
    rw [← hf2 _ hsp _ a ha]
    congr 1
    funext i
    rw [← mk_comb]
    exact inj _ _ (cong_trans (cong_symm (hy i).1) (cong_trans (cong_mono hle (hr i)) (cong_symm (hcomb _))))
  · rw [mul_zero]
    by_contra h0
    obtain ⟨a, hdet, ha⟩ := exists_matrix e _ _ hsp (hf0 _ h0)
    obtain ⟨p, hp, q, hq, epq⟩ := Ideal.isCoprime_iff_exists.1 hcop
    let a' : Matrix (Fin r) (Fin r) (𝓞 E) := p • a + q • 1
    have e1 : ∀ j i, a' j i - a j i ∈ J := fun j i => by
      have : a' j i - a j i = q * ((1 : Matrix (Fin r) (Fin r) (𝓞 E)) j i - a j i) := by
        simp only [a', Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        linear_combination a j i * epq
      rw [this]; exact Ideal.mul_mem_right _ _ hq
    have e2 : ∀ j i, a' j i - (1 : Matrix (Fin r) (Fin r) (𝓞 E)) j i ∈ 𝔐 := fun j i => by
      have : a' j i - (1 : Matrix (Fin r) (Fin r) (𝓞 E)) j i =
          p * (a j i - (1 : Matrix (Fin r) (Fin r) (𝓞 E)) j i) := by
        simp only [a', Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        linear_combination (1 : Matrix (Fin r) (Fin r) (𝓞 E)) j i * epq
      rw [this]; exact Ideal.mul_mem_right _ _ hp
    have hd : ∀ (I : Ideal (𝓞 E)) (b : Matrix (Fin r) (Fin r) (𝓞 E)), (∀ j i, a' j i - b j i ∈ I) →
        IsCoprime (Ideal.span {b.det}) I → IsCoprime (Ideal.span {a'.det}) I := fun I b hb hI => by
      rw [cop_iff_isUnit, RingHom.map_det] at hI ⊢
      convert hI using 2
      ext j i
      exact Ideal.Quotient.eq.2 (hb j i)
    have hu : IsUnit (a'.map (Ideal.Quotient.mk D.𝔪)) := by
      rw [Matrix.isUnit_iff_isUnit_det]
      have : IsCoprime (Ideal.span {a'.det}) D.𝔪 := hprod ▸ IsCoprime.mul_right
        (hd _ 1 e2 (by rw [Matrix.det_one]; exact cop_one)) (hd _ a e1 hdet)
      rwa [cop_iff_isUnit, RingHom.map_det] at this
    refine h ⟨⟨⟨hu.unit, hgrp _ fun i j => ⟨_, e2 i j, ?_⟩⟩, a', rfl, fun i => ?_⟩, hy'⟩
    · simp [Matrix.one_apply]
    · rw [hprod]
      refine cong_glue hcop (cong_trans (hy i).2 (cong_symm ?_)) (cong_trans (hy i).1 ?_)
      · simpa [Matrix.one_apply] using cong_coeff' D.β_mem fun j => e2 j i
      · refine cong_trans ?_ (cong_trans (hcomb fun j => a j i) (cong_symm (cong_coeff' D.β_mem fun j => e1 j i)))
        have := (Submodule.Quotient.eq _).1 ((ha i).trans (mk_comb _ _).symm)
        refine ⟨s, hs', ?_⟩
        rw [← map_sub]
        refine Submodule.smul_induction_on this (fun m hm x _ => ?_) fun x y hx hy => ?_
        · rw [map_smul, smul_comm]; exact Submodule.smul_mem_smul hm (h1 _ (hδ x))
        · rw [map_add, smul_add]; exact add_mem hx hy
end GlobalTheory.LevelTied
