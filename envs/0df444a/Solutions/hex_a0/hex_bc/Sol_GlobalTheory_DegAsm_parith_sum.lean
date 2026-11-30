-- Prove2me | solution 1 for GlobalTheory.DegAsm.parith_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T00:51:30.776847+00:00
-- url     : https://prove2.me/submissions/9d83db55-4758-481e-af1f-59231bd5decd

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_0a.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AdaptSelf
import Definitions.hex_49.hex_50.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PairBdNonneg
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_c5.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SumPairBdMulDatBdLe
import Theorems.hex_b2.hex_72.Thm_GlobalTheory_DegAsm_parith_rest
import Theorems.hex_7e.hex_54.Thm_GlobalTheory_DegAsm_parith_pair
import Theorems.hex_88.hex_0d.Thm_GlobalTheory_DegAsm_parith_cancel
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
attribute [local simp] Formalism.H.dualEquiv_apply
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



set_option autoImplicit false
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt GlobalTheory.DegAsm
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.DegAsm
namespace GlobalTheory.DegAsm
theorem _root_.solution (K : Type) [Field K] [NumberField K] [StarRing K] (k g r T : ℕ) (hr : 1 ≤ r) (A S S' Del Del' Db Db' : ℝ)
    (hA : 1 ≤ A) (hS : 1 ≤ S) (hS' : 1 ≤ S') (hD : 1 ≤ Del) (hD' : 1 ≤ Del') (hDb : 1 ≤ Db) (hDb' : 1 ≤ Db')
    (hDA : Del ≤ A * S ^ 2) (hDA' : Del' ≤ A * S' ^ 2) (hDbA : Db ≤ (A * S ^ 2) ^ r) (hDbA' : Db' ≤ (A * S' ^ 2) ^ r)
    (hT : 1 ≤ T) (hTA : (T : ℝ) ^ Formalism.HermitianLatticesTheory.fDeg K ≤ A) (hc : cf K ≤ 4 * r) (hv : 1 ≤ Formalism.HermitianLatticesTheory.vInv K)
    (h8 : 8 ^ (r + 1) ≤ A) (hf : (Formalism.HermitianLatticesTheory.fDeg K : ℝ) ^ 2 ≤ A)
    (hsm : (32 / (g : ℝ)) ^ (k * Formalism.HermitianLatticesTheory.fDeg K) * ((4 * k * Formalism.HermitianLatticesTheory.fDeg K : ℕ) : ℝ) ^ (4 * Formalism.HermitianLatticesTheory.fDeg K) * A ^ 42 ≤ 1 / 2)
    (hco : 2 + 2 * ((20 * (Formalism.HermitianLatticesTheory.fDeg K : ℝ) * (2 * Formalism.HermitianLatticesTheory.vInv K) ^ 2) ^ (2 * (Formalism.HermitianLatticesTheory.fDeg K : ℝ) * (6 + cf K)) *
      (2 * Formalism.HermitianLatticesTheory.vInv K) ^ Formalism.HermitianLatticesTheory.fDeg K) ≤ A ^ 183) :
    ∑ x ∈ Finset.Icc 1 ⌊Del⌋₊, ∑ x' ∈ Finset.Icc 1 ⌊Del'⌋₊, pairBd K k g r T x x' *
      (datBd K k r Del Db ((T : ℝ) ^ Formalism.HermitianLatticesTheory.fDeg K) x * datBd K k r Del' Db' ((T : ℝ) ^ Formalism.HermitianLatticesTheory.fDeg K) x') ≤
      (Del ^ ((k : ℝ) / 2) * (A * S ^ 2) ^ (300000 * r ^ 4) * S ^ (14 * k)) *
        (Del' ^ ((k : ℝ) / 2) * (A * S' ^ 2) ^ (300000 * r ^ 4) * S' ^ (14 * k)) := by
  have hS2 : 1 ≤ S ^ 2 := one_le_pow₀ hS
  have hS2' : 1 ≤ S' ^ 2 := one_le_pow₀ hS'
  have hAU : A ≤ A * S ^ 2 := le_mul_of_one_le_right (by linarith) hS2
  have hAU' : A ≤ A * S' ^ 2 := le_mul_of_one_le_right (by linarith) hS2'
  have hR := parith_rest r hr (cf K) (Formalism.HermitianLatticesTheory.fDeg K) Del Db ((T : ℝ) ^ Formalism.HermitianLatticesTheory.fDeg K) (A * S ^ 2) hc (by linarith)
    (by linarith) (by linarith) hD hDA (by positivity) (by linarith) (by linarith) hDbA
  have hR' := parith_rest r hr (cf K) (Formalism.HermitianLatticesTheory.fDeg K) Del' Db' ((T : ℝ) ^ Formalism.HermitianLatticesTheory.fDeg K) (A * S' ^ 2) hc (by linarith)
    (by linarith) (by linarith) hD' hDA' (by positivity) (by linarith) (by linarith) hDbA'
  have hfl : (⌊Del⌋₊ : ℝ) ≤ A * S ^ 2 := le_trans (Nat.floor_le (by linarith)) hDA
  have hfl' : (⌊Del'⌋₊ : ℝ) ≤ A * S' ^ 2 := le_trans (Nat.floor_le (by linarith)) hDA'
  set U := A * S ^ 2 with hU
  set U' := A * S' ^ 2 with hU'
  have hU1 : 1 ≤ U := by linarith
  have hU1' : 1 ≤ U' := by linarith
  have hD0 : 0 ≤ Del := by linarith
  have hD0' : 0 ≤ Del' := by linarith
  set C := (Del ^ ((k : ℝ) / 2) * Del' ^ ((k : ℝ) / 2)) *
    ((U * U') ^ (96 * r + 183) * (S * S') ^ (14 * k) * (U ^ (250000 * r ^ 4) * U' ^ (250000 * r ^ 4))) with hC
  have hC0 : 0 ≤ C := by positivity
  have hterm : ∀ x ∈ Finset.Icc 1 ⌊Del⌋₊, ∀ x' ∈ Finset.Icc 1 ⌊Del'⌋₊, pairBd K k g r T x x' *
      (datBd K k r Del Db ((T : ℝ) ^ Formalism.HermitianLatticesTheory.fDeg K) x * datBd K k r Del' Db' ((T : ℝ) ^ Formalism.HermitianLatticesTheory.fDeg K) x') ≤ C := by
    intro x hx x' hx'
    obtain ⟨hx1, hx2⟩ := Finset.mem_Icc.1 hx
    obtain ⟨hx1', hx2'⟩ := Finset.mem_Icc.1 hx'
    have hxU : (x : ℝ) ≤ U := le_trans (by exact_mod_cast hx2) hfl
    have hxU' : (x' : ℝ) ≤ U' := le_trans (by exact_mod_cast hx2') hfl'
    have hP := parith_pair K k g r T x x' hr A S S' hA hS hS' hx1 hx1' hxU hxU' hT hTA hc hv hsm hco
    have hx0 : (0 : ℝ) < x := by exact_mod_cast hx1
    have hx0' : (0 : ℝ) < x' := by exact_mod_cast hx1'
    rw [hC, ← parith_cancel x x' Del Del' _ hx0 hx0' hD0 hD0']
    unfold datBd
    calc _ ≤ (((x : ℝ) * x') ^ ((k : ℝ) / 2) * ((U * U') ^ (96 * r + 183) * (S * S') ^ (14 * k))) *
          (((Del / x) ^ ((k : ℝ) / 2) * U ^ (250000 * r ^ 4)) * ((Del' / x') ^ ((k : ℝ) / 2) * U' ^ (250000 * r ^ 4))) := by
          gcongr
      _ = _ := by ring
  calc _ ≤ ∑ x ∈ Finset.Icc 1 ⌊Del⌋₊, ∑ x' ∈ Finset.Icc 1 ⌊Del'⌋₊, C :=
        Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun x' hx' => hterm x hx x' hx'
    _ = (⌊Del⌋₊ : ℝ) * (⌊Del'⌋₊ * C) := by simp
    _ ≤ U * (U' * C) := by gcongr
    _ = (Del ^ ((k : ℝ) / 2) * U ^ (1 + (96 * r + 183) + 250000 * r ^ 4) * S ^ (14 * k)) *
        (Del' ^ ((k : ℝ) / 2) * U' ^ (1 + (96 * r + 183) + 250000 * r ^ 4) * S' ^ (14 * k)) := by
        rw [hC, pow_add U, pow_add U, pow_add U', pow_add U', mul_pow U, mul_pow S, pow_one, pow_one]
        generalize U ^ (96 * r + 183) = a1
        generalize U' ^ (96 * r + 183) = a2
        generalize U ^ (250000 * r ^ 4) = a3
        generalize U' ^ (250000 * r ^ 4) = a4
        generalize S ^ (14 * k) = a5
        generalize S' ^ (14 * k) = a6
        ring
    _ ≤ _ := by
        have a3 : r ≤ r ^ 4 := Nat.le_self_pow (by norm_num) r
        have : 1 + (96 * r + 183) + 250000 * r ^ 4 ≤ 300000 * r ^ 4 := by omega
        gcongr
end GlobalTheory.DegAsm
