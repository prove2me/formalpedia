-- Prove2me | solution 1 for Formalism.MainNotions.WeilJacquetShalikaLaw.Proof.first_term_size_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:49:33.826624+00:00
-- url     : https://prove2.me/submissions/ee03c0c0-de7d-4277-a1f0-5d39ef2762b5

import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_AdmissibleIntegers_FirstTermSizeBound
import Theorems.hex_b4.hex_f9.Thm_Formalism_MainNotions_WeilJacquetShalikaLaw_Proof_sz_mertens
import Theorems.hex_7d.hex_0d.Thm_Formalism_MainNotions_WeilJacquetShalikaLaw_Proof_sz_FkindA_le
import Theorems.hex_af.hex_2b.Thm_Formalism_MainNotions_WeilJacquetShalikaLaw_Proof_sz_sumW
import Theorems.hex_2a.hex_c7.Thm_P2M_Formalism_MainNotions_WeilJacquetShalikaLaw_Proof_sz_b__pos_35b78f13d698
import Theorems.hex_a7.hex_d3.Thm_Formalism_MainNotions_WeilJacquetShalikaLaw_Proof_sz_n_pos
import Theorems.hex_18.hex_19.Thm_P2M_Formalism_MainNotions_WeilJacquetShalikaLaw_Proof_sz_w___pos_2807aaf484f3
import Theorems.hex_68.hex_6a.Thm_P2M_Formalism_MainNotions_WeilJacquetShalikaLaw_Proof_sz_X___ge_b628166933d8
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow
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


section
noncomputable section
open scoped BigOperators
open NumberField IsDedekindDomain Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.G Formalism.MainNotions Formalism.MainNotions.WeilJacquetShalikaLaw
namespace Formalism.MainNotions.WeilJacquetShalikaLaw.Proof
private theorem primesLE_eq_filter_prime_range (n : ℕ) :
    Nat.primesLE n = Finset.filter Nat.Prime (Finset.range (n + 1)) := by
  ext p
  simp [Nat.primesLE, Nat.mem_primesBelow]
private theorem card_HH_eq_n (D : D7) : Fintype.card (HH D) = D.R.n := by
  rw [← Nat.card_eq_fintype_card]
  show Nat.card (Fin D.R.ord) = D.R.ord
  simp
end Formalism.MainNotions.WeilJacquetShalikaLaw.Proof
end
end

set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField IsDedekindDomain Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.G Formalism.MainNotions Formalism.MainNotions.WeilJacquetShalikaLaw
open Formalism Formalism.MainNotions Formalism.MainNotions.WeilJacquetShalikaLaw Formalism.MainNotions.WeilJacquetShalikaLaw.Proof
namespace Formalism.MainNotions.WeilJacquetShalikaLaw.Proof
theorem _root_.solution (D : D7) (L : SizeData₂ D) : ErrorFirstTermSize D L 12 := by
  intro _hS hK j hj
  have hn := sz_n_pos D.R
  have hnR : (1 : ℝ) ≤ D.R.n := by exact_mod_cast hn
  have hb := sz_b'_pos L.sc
  have hw := sz_w''_pos L.sc D.R
  have hx := L.sc.one_lt_alt
  have hk : (1 : ℝ) ≤ D.R.k := by
    have h1 := D.R.m_add_three_le_k
    have h2 := D.R.two_le_m
    exact_mod_cast (by omega : 1 ≤ D.R.k)
  have hk0 : (0 : ℝ) ≤ D.R.k := by linarith
  have hTT : (D.host.TT.card : ℝ) ≤ D.R.n := by
    rw [← card_HH_eq_n D]
    exact_mod_cast Finset.card_le_univ _
  have hw'' : L.sc.w'' D.R.n ≤ L.sc.b' := by
    unfold Scale.w''
    exact div_le_self hb.le (by nlinarith)
  have hB0 : 0 ≤ 2 * (D.host.TT.card : ℝ) * L.sc.b' + 2 * (D.R.n : ℝ) * L.sc.w'' D.R.n := by positivity
  have hB4 : 2 * (D.host.TT.card : ℝ) * L.sc.b' + 2 * (D.R.n : ℝ) * L.sc.w'' D.R.n ≤
      4 * D.R.n * L.sc.b' := by
    nlinarith [mul_le_mul_of_nonneg_right hTT hb.le,
      mul_le_mul_of_nonneg_left hw'' (by linarith : (0 : ℝ) ≤ D.R.n)]
  have hpart : ∀ p : ℕ, p.Prime → IsResidueClassZero D p → hP D p ≠ 0 →
      max 0 (FkindA D j p) ≤
        2 * (D.R.k : ℝ) / p * (2 * (D.host.TT.card : ℝ) * L.sc.b' + 2 * (D.R.n : ℝ) * L.sc.w'' D.R.n) ∧
      2 * (D.R.k : ℝ) / p * (2 * (D.host.TT.card : ℝ) * L.sc.b' + 2 * (D.R.n : ℝ) * L.sc.w'' D.R.n) ≤
        8 * (D.R.k : ℝ) * D.R.n * L.sc.b' / p := by
    intro p hp hC _
    have hns : ¬ IsSg D p := by
      unfold IsSg
      rw [hC]
      simp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hp0 : (0 : ℝ) < p := by linarith
    have hF := sz_FkindA_le j p hns
    have hW := sz_sumW hK j hj hw.le
    have hγ0 : 0 ≤ (p : ℝ) / ((p : ℝ) ^ 2 - 1) := div_nonneg hp0.le (by nlinarith)
    have hγ : (p : ℝ) / ((p : ℝ) ^ 2 - 1) ≤ 2 / p := by
      rw [div_le_div_iff₀ (by nlinarith) hp0]
      nlinarith
    have hk1 : 0 ≤ (D.R.k : ℝ) - 1 := by linarith
    constructor
    · apply max_le
      · positivity
      · calc FkindA D j p
            ≤ (p : ℝ) / ((p : ℝ) ^ 2 - 1) * (((D.R.k : ℝ) - 1) * ∑ t : HH D, wPl D j (false, t)) := hF
          _ ≤ (p : ℝ) / ((p : ℝ) ^ 2 - 1) * (((D.R.k : ℝ) - 1) *
              (2 * (D.host.TT.card : ℝ) * L.sc.b' + 2 * (D.R.n : ℝ) * L.sc.w'' D.R.n)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hW hk1) hγ0
          _ ≤ 2 / p * ((D.R.k : ℝ) *
              (2 * (D.host.TT.card : ℝ) * L.sc.b' + 2 * (D.R.n : ℝ) * L.sc.w'' D.R.n)) :=
            mul_le_mul hγ (by nlinarith) (mul_nonneg hk1 hB0) (by positivity)
          _ = 2 * (D.R.k : ℝ) / p *
              (2 * (D.host.TT.card : ℝ) * L.sc.b' + 2 * (D.R.n : ℝ) * L.sc.w'' D.R.n) := by ring
    · calc 2 * (D.R.k : ℝ) / p *
            (2 * (D.host.TT.card : ℝ) * L.sc.b' + 2 * (D.R.n : ℝ) * L.sc.w'' D.R.n)
          ≤ 2 * (D.R.k : ℝ) / p * (4 * D.R.n * L.sc.b') :=
            mul_le_mul_of_nonneg_left hB4 (by positivity)
        _ = 8 * (D.R.k : ℝ) * D.R.n * L.sc.b' / p := by ring
  refine ⟨hpart, ?_⟩
  intro S hS
  have hX := sz_X''_ge L.sc D.R
  have hX0 : 0 < L.sc.X'' D.R.n := lt_of_lt_of_le (Real.exp_pos 1) hX
  have hlogX : 1 ≤ Real.log (L.sc.X'' D.R.n) := by
    have h := Real.log_le_log (Real.exp_pos 1) hX
    rwa [Real.log_exp] at h
  have hN1 : 1 ≤ ⌊L.sc.X'' D.R.n⌋₊ := by
    apply Nat.le_floor
    have h := Real.add_one_le_exp 1
    push_cast
    linarith
  have hNle : (⌊L.sc.X'' D.R.n⌋₊ : ℝ) ≤ L.sc.X'' D.R.n := Nat.floor_le hX0.le
  have hsub : S ⊆ Nat.primesLE ⌊L.sc.X'' D.R.n⌋₊ := by
    intro p hp
    obtain ⟨hpp, -, -, hpX⟩ := hS p hp
    rw [primesLE_eq_filter_prime_range, Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le (Nat.le_floor hpX), hpp⟩
  have hM := sz_mertens ⌊L.sc.X'' D.R.n⌋₊ hN1
  have hlogN : Real.log (⌊L.sc.X'' D.R.n⌋₊ : ℝ) ≤ Real.log (L.sc.X'' D.R.n) :=
    Real.log_le_log (by exact_mod_cast hN1) hNle
  have hlog4 : Real.log 4 ≤ 2 * Real.log (L.sc.X'' D.R.n) := by
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    have h2 := Real.log_two_lt_d9
    linarith
  have hSsum : ∑ p ∈ S, Real.log p / p ≤ ∑ p ∈ Nat.primesLE ⌊L.sc.X'' D.R.n⌋₊, Real.log p / p := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro p _ _
    exact div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
  have hK8 : 0 ≤ 8 * (D.R.k : ℝ) * D.R.n * L.sc.b' := by positivity
  calc ∑ p ∈ S, Real.log p * max 0 (FkindA D j p)
      ≤ ∑ p ∈ S, Real.log p * (8 * (D.R.k : ℝ) * D.R.n * L.sc.b' / p) := by
        apply Finset.sum_le_sum
        intro p hp
        obtain ⟨hpp, hC, hh, -⟩ := hS p hp
        have h := hpart p hpp hC hh
        exact mul_le_mul_of_nonneg_left (h.1.trans h.2) (Real.log_natCast_nonneg _)
    _ = 8 * (D.R.k : ℝ) * D.R.n * L.sc.b' * ∑ p ∈ S, Real.log p / p := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p _
        ring
    _ ≤ 8 * (D.R.k : ℝ) * D.R.n * L.sc.b' * (3 * Real.log (L.sc.X'' D.R.n)) := by
        apply mul_le_mul_of_nonneg_left _ hK8
        linarith
    _ = 12 * (D.R.k : ℝ) * D.R.f * L.sc.b' * Real.log (L.sc.X'' D.R.n) := by
        unfold Ranks.f
        push_cast
        ring
end Formalism.MainNotions.WeilJacquetShalikaLaw.Proof
