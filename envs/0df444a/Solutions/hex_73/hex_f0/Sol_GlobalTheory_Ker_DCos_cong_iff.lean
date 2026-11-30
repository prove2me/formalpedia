-- Prove2me | solution 1 for GlobalTheory.Ker.DCos.cong_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:07:10.977406+00:00
-- url     : https://prove2.me/submissions/3beeda0e-41d4-493a-8e59-93eef795706c

import Mathlib
import Definitions.hex_5b.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsWeakOfDatum
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_99.hex_71.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsDvdCoprimeMulPow
import Theorems.hex_a7.hex_74.Thm_GlobalTheory_Ker_DCos_exists_dvd_coprime_mul_pow
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b9.hex_ac.Thm_GlobalTheory_SW_Base_mem_stdL
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker
open GlobalTheory.SW hiding Level
open GlobalTheory.Dict (hx pv)
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open scoped TensorProduct ComplexConjugate Real Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Ker GlobalTheory.Ker.DCos
variable {R : Type} [CommRing R] {k : ℕ}
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.Ker.DCos
theorem _root_.solution (ι : E →+* R) {H : AddSubgroup (Fin k → R)} {M : ℕ} (hM : 0 < M) {e b : R}
    (h1 : e + b * M = 1) (h0 : e * b = 0) (hb : ∀ u ∈ H, (fun i => b * u i) ∈ H)
    (hstd : ∀ v : Fin k → E, (fun i => ι (v i)) ∈ H ↔ v ∈ stdL E k)
    (hint : ∀ y : Matrix (Fin k) (Fin k) E, IntM y → ∀ u ∈ H, y.map ι *ᵥ u ∈ H)
    {m : Matrix (Fin k) (Fin k) R} {δ : Matrix (Fin k) (Fin k) E} (hm : e • m = e • δ.map ι)
    (hmH : ∀ u ∈ H, m *ᵥ u ∈ H) :
    (∀ u ∈ H, ∃ u' ∈ H, m *ᵥ u - u = M • u') ↔
      ∃ s : ℕ, 0 < s ∧ s.Coprime M ∧
        ∃ y : Matrix (Fin k) (Fin k) E, IntM y ∧ (s : E) • (δ - 1) = (M : E) • y := by
  have hb' : ∀ u ∈ H, b • u ∈ H := hb
  have hn : ∀ (n : ℤ), ∀ u ∈ H, (n : R) • u ∈ H := fun n u hu => by
    rw [Int.cast_smul_eq_zsmul]; exact H.zsmul_mem hu n
  have hn' : ∀ (n : ℕ), ∀ u ∈ H, (n : R) • u ∈ H := fun n u hu => by
    simpa using hn n u hu
  have he : ∀ u ∈ H, e • u ∈ H := fun u hu => by
    have : e = 1 - b * M := eq_sub_of_add_eq h1
    rw [this, sub_smul, one_smul, mul_smul]
    exact H.sub_mem hu (hb' _ (hn' _ _ hu))
  have hz : ∀ u, e • (m *ᵥ u - u) = e • ((δ - 1).map ι *ᵥ u) := fun u => by
    rw [smul_sub, ← Matrix.smul_mulVec, hm, Matrix.map_sub _ (map_sub ι), Matrix.map_one _ (map_zero ι) (map_one ι),
      Matrix.sub_mulVec, Matrix.one_mulVec, smul_sub, Matrix.smul_mulVec]
  have hM0 : (M : E) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  constructor
  · intro h
    let w : Matrix (Fin k) (Fin k) E := (M : E)⁻¹ • (δ - 1)
    obtain ⟨N, hN0, hN⟩ : ∃ N : ℕ, 0 < N ∧ ∀ i j, IsIntegral ℤ ((N : E) * w i j) := by
      obtain ⟨y, hy, h⟩ := exists_integral_multiples ℤ ℚ (L := E)
        (Finset.univ.image fun p : Fin k × Fin k => w p.1 p.2)
      refine ⟨y.natAbs, Int.natAbs_pos.2 hy, fun i j => ?_⟩
      have := h (w i j) (Finset.mem_image.2 ⟨(i, j), Finset.mem_univ _, rfl⟩)
      rw [zsmul_eq_mul] at this
      rcases Int.natAbs_eq y with e | e
      · rw [e] at this; simpa using this
      · rw [e] at this; simpa using this.neg
    obtain ⟨s, n, hs, hc, t, ht⟩ := exists_dvd_coprime_mul_pow M N hN0
    refine ⟨s, hs, hc, (s : E) • w, fun i j => ?_, ?_⟩
    · have hj : (fun i => ι ((Pi.single j 1 : Fin k → E) i)) ∈ H :=
        (hstd _).2 (Submodule.subset_span ⟨j, rfl⟩)
      obtain ⟨u', hu', e1⟩ := h _ hj
      have e2 := hz (fun i => ι ((Pi.single j 1 : Fin k → E) i))
      rw [e1] at e2
      have e3 : e • (fun i => ι (w i j)) = e • u' := by
        funext i
        have := congrFun e2 i
        rw [Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, ← Function.comp_def, ← RingHom.map_mulVec] at this
        simp only [Matrix.mulVec_single_one, smul_eq_mul, nsmul_eq_mul, Matrix.col_apply] at this
        have hMi : ι (M : E)⁻¹ * (M : R) = 1 := by
          rw [← map_natCast ι, ← map_mul, inv_mul_cancel₀ hM0, map_one]
        change e * ι ((M : E)⁻¹ * (δ - 1) i j) = e * u' i
        rw [map_mul]
        linear_combination (-ι (M : E)⁻¹) * this + e * u' i * hMi
      have hNw : (fun i => ι ((N : E) * w i j)) ∈ H :=
        (hstd fun i => (N : E) * w i j).2 ((SW.Base.mem_stdL _).2 fun i => hN i j)
      have hpow : ∀ n : ℕ, e + b ^ (n + 1) * (M : R) ^ (n + 1) = 1 := by
        intro n
        induction n with
        | zero => simpa using h1
        | succ n ih => linear_combination (b * M) * ih + h1 - (M : R) * h0
      have hbp : ∀ n : ℕ, ∀ u ∈ H, b ^ n • u ∈ H := by
        intro n
        induction n with
        | zero => intro u hu; simpa using hu
        | succ n ih => intro u hu; rw [pow_succ, mul_smul]; exact ih _ (hb' _ hu)
      have ht' : (s : R) * (M : R) ^ n = N * t := by exact_mod_cast congrArg (Nat.cast : ℕ → R) ht
      have key : (fun i => ι ((s : E) * w i j)) = (s : R) • e • (fun i => ι (w i j)) +
          b ^ (n + 1) • ((t * M : ℕ) : R) • (fun i => ι ((N : E) * w i j)) := by
        funext i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_mul, map_natCast, Nat.cast_mul]
        linear_combination (-(s : R) * ι (w i j)) * hpow n + (b ^ (n + 1) * M * ι (w i j)) * ht'
      have : (fun i => ι ((s : E) * w i j)) ∈ H := by
        rw [key, e3]
        exact H.add_mem (hn' _ _ (he _ hu')) (hbp _ _ (hn' _ _ hNw))
      exact (SW.Base.mem_stdL _).1 ((hstd fun i => (s : E) * w i j).1 this) i
    · rw [smul_comm, smul_smul (M : E), mul_inv_cancel₀ hM0, one_smul]
  · rintro ⟨s, hs, hc, y, hy, e1⟩ u hu
    obtain ⟨p, q, hpq⟩ : IsCoprime (s : ℤ) (M : ℤ) := Nat.isCoprime_iff_coprime.2 hc
    have hpq' : (p : R) * s + q * M = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → R) hpq
    have hzH : m *ᵥ u - u ∈ H := H.sub_mem (hmH u hu) hu
    have e2 : (s : R) • ((δ - 1).map ι *ᵥ u) = (M : R) • (y.map ι *ᵥ u) := by
      rw [← Matrix.smul_mulVec, ← Matrix.smul_mulVec]
      congr 1
      ext i j
      have := congrArg ι (congrFun (congrFun e1 i) j)
      simpa using this
    have e3 := hz u
    generalize m *ᵥ u - u = z at *
    refine ⟨(p : R) • e • (y.map ι *ᵥ u) + (p : R) • (s : R) • b • z + (q : R) • z,
      H.add_mem (H.add_mem (hn _ _ (he _ (hint y hy u hu))) (hn _ _ (hn' _ _ (hb' _ hzH)))) (hn _ _ hzH), ?_⟩
    funext i
    have a2 := congrFun e2 i
    have a3 := congrFun e3 i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul] at a2 a3 ⊢
    linear_combination (-z i) * hpq' - (p * s * z i) * h1 + (p * s) * a3 + (p * e) * a2
end GlobalTheory.Ker.DCos
