-- Prove2me | solution 1 for UpperTheory.BernoulliSumsFrobeniusOrbits.topsBase
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T05:03:21.981956+00:00
-- url     : https://prove2.me/submissions/35dce766-62b4-4d3a-8552-139f5eb5410a

import Definitions.hex_33.hex_ea.Def_Development_AutomorphicArithmetic_ThickFrames_MarkedLow
import Definitions.hex_9b.hex_3e.Def_Formalism_LocalToGlobal_GlobalTheory_IsResidueClassZero
import Definitions.hex_1f.hex_c3.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_ExplicitFormulaErrorOfHostConditions
import Definitions.hex_dd.hex_52.Def_Development_AutomorphicArithmetic_ThickFrames_topsFrame
import Definitions.hex_0c.hex_c3.Def_Development_AutomorphicArithmetic_ThickFrames_topsBase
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
import Theorems.hex_60.hex_81.Thm_UpperTheory_BernoulliSumsFrobeniusOrbits_topsFrame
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
open Finset UpperTheory.BernoulliSumsFrobeniusOrbits Formalism.G0
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.GlobalTheoryTheory Classical
private theorem logb_le' {x eps Co k p : ℝ} (he : 0 < eps) (he' : eps < 1 / 52) (hCo : 1 ≤ Co) (hx : 16 ≤ x) (hk0 : 0 < k)
    (hk : k ≤ 2 * x ^ (9 / 2 + 10 * eps)) (hp : x ^ (eps / (5 * Co)) < p) :
    Real.logb p ((k * x ^ (26 : ℝ)) ^ 4) ≤ 620 * Co / eps := by
  have hx0 : 0 < x := by linarith
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  have hl2 : 4 * Real.log 2 ≤ Real.log x := by
    have h16 : Real.log 16 = 4 * Real.log 2 := by
      rw [show (16:ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
      norm_num
    rw [← h16]
    exact Real.log_le_log (by norm_num) hx
  have hlk : Real.log k ≤ Real.log 2 + (9 / 2 + 10 * eps) * Real.log x := by
    have h := Real.log_le_log hk0 hk
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hx0] at h
    exact h
  have hCo0 : 0 < Co := by linarith
  have hlp : eps / (5 * Co) * Real.log x < Real.log p := by
    have hp0 : 0 < x ^ (eps / (5 * Co)) := by positivity
    have h := Real.log_lt_log hp0 hp
    rwa [Real.log_rpow hx0] at h
  have hlp0 : 0 < Real.log p := lt_trans (by positivity) hlp
  have hnum : Real.log ((k * x ^ (26:ℝ)) ^ 4) = 4 * Real.log k + 104 * Real.log x := by
    rw [Real.log_pow, Real.log_mul hk0.ne' (by positivity), Real.log_rpow hx0]
    push_cast
    ring
  have heL : eps * Real.log x ≤ 1 / 52 * Real.log x := mul_le_mul_of_nonneg_right he'.le hL.le
  have h1 : 4 * Real.log k + 104 * Real.log x ≤ 124 * Real.log x := by nlinarith
  have h2 : 124 * Real.log x = 620 * Co / eps * (eps / (5 * Co) * Real.log x) := by
    field_simp
    ring
  have h3 : 620 * Co / eps * (eps / (5 * Co) * Real.log x) ≤ 620 * Co / eps * Real.log p :=
    mul_le_mul_of_nonneg_left hlp.le (by positivity)
  rw [Real.logb, hnum, div_le_iff₀ hlp0]
  linarith
private theorem ltwo_le' (B : Arith.Base) {eps Co : ℝ} (he : 0 < eps) (he' : eps < 1 / 52) (hCo : 1 ≤ Co) (hx : 16 ≤ B.sc.x)
    (hk : (B.R.k : ℝ) ≤ 2 * B.sc.x ^ (9 / 2 + 10 * eps))
    (hp : ∀ p : ℕ, p.Prime → B.IsResidueClassZero p → B.sc.x ^ (eps / (5 * Co)) < p) :
    (B.Ltwo : ℝ) ≤ 2 * (620 * Co / eps + 1) := by
  have hCo0 : 0 < Co := by linarith
  have hb0 : 0 ≤ 620 * Co / eps := by positivity
  have hk0 : (0:ℝ) < B.R.k := by
    have h3 := B.R.m_add_three_le_k
    exact_mod_cast (show 0 < B.R.k by omega)
  have hmem : ∀ l ∈ {l | ∃ p, Nat.Prime p ∧ B.cls p = PrimeClass.inertClass ∧ l = B.L1 p},
      l ≤ ⌊620 * Co / eps + 1⌋₊ := by
    rintro l ⟨p, hpr, hc, rfl⟩
    apply Nat.le_floor
    have hlog := logb_le' he he' hCo hx hk0 hk (hp p hpr hc)
    have hA : Scale.A = 26 := rfl
    unfold Arith.Base.L1
    rw [hA]
    calc (⌈Real.logb p ((B.R.k * B.sc.x ^ (26:ℝ)) ^ 4)⌉₊ : ℝ) ≤ ⌈620 * Co / eps⌉₊ := by
          exact_mod_cast Nat.ceil_mono hlog
      _ ≤ 620 * Co / eps + 1 := (Nat.ceil_lt_add_one hb0).le
  have hs : sSup {l | ∃ p, Nat.Prime p ∧ B.cls p = PrimeClass.inertClass ∧ l = B.L1 p} ≤
      ⌊620 * Co / eps + 1⌋₊ := csSup_le' hmem
  have hf : ((⌊620 * Co / eps + 1⌋₊ : ℕ) : ℝ) ≤ 620 * Co / eps + 1 := Nat.floor_le (by positivity)
  have hs' : ((sSup {l | ∃ p, Nat.Prime p ∧ B.cls p = PrimeClass.inertClass ∧ l = B.L1 p} : ℕ) : ℝ) ≤
      620 * Co / eps + 1 := le_trans (by exact_mod_cast hs) hf
  unfold Arith.Base.Ltwo
  push_cast
  linarith
private theorem bsH_orb' {φ : Formalism.HC.Frame} (h t : φ.A) : ∃ i : ℕ, Arith.bsH h t + i • h = t := by
  unfold Arith.bsH
  split_ifs with hex
  · exact Nat.find_spec hex
  · exact ⟨0, by simp⟩
end

set_option autoImplicit false
open Finset UpperTheory.BernoulliSumsFrobeniusOrbits Formalism.G0
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.GlobalTheoryTheory Classical
namespace UpperTheory.BernoulliSumsFrobeniusOrbits
theorem _root_.solution :
    ∀ eps Co : ℝ, 0 < eps → eps < 1 / 52 → 1 ≤ Co → ∃ Cb x₀ : ℝ, 0 < Cb ∧ ∀ (B : Arith.Base) (h : ℕ → B.H),
      B.sc.eps = eps → x₀ ≤ B.sc.x → B.sc.x ^ (2 + 8 * eps) / 2 ≤ (B.R.n : ℝ) → (B.R.n : ℝ) ≤ Co * B.sc.x ^ (2 + 8 * eps) →
      (B.R.toFrame.o : ℝ) ≤ Co → (B.R.k : ℝ) ≤ 2 * B.sc.x ^ (9 / 2 + 10 * eps) →
      (∀ p : ℕ, p.Prime → B.IsResidueClassZero p → B.sc.x ^ (eps / (5 * Co)) < p) →
      ∃ TT : Finset B.R.A, B.sc.delta1 * B.R.n / 2 ≤ (TT.card : ℝ) ∧ (TT.card : ℝ) ≤ 2 * B.sc.delta1 * B.R.n ∧
        B.R.toFrame.Shares TT (B.sc.x ^ (-1 + eps)) ∧
        ∑ p ∈ (Finset.range ⌈B.sc.X'⌉₊).filter (fun p => p.Prime ∧ B.IsResidueClassZero p ∧ B.sc.x ^ (B.sc.eps / 4) ≤ (addOrderOf (h p) : ℝ)),
            Real.log p / p * ((TT.filter (fun t => ¬ Arith.Loc.Good { B with TT := TT } (h p)
              (Arith.bsH (Arith.Loc.stepP { B with TT := TT } (h p) p) t))).card : ℝ) ≤
          4 * (Cb * B.sc.x ^ (-2 : ℝ)) * B.sc.delta1 * B.R.n *
            ∑ p ∈ (Finset.range ⌈B.sc.X'⌉₊).filter (fun p => p.Prime ∧ B.IsResidueClassZero p ∧ B.sc.x ^ (B.sc.eps / 4) ≤ (addOrderOf (h p) : ℝ)),
              Real.log p / p := by
  intro eps Co he he' hCo
  obtain ⟨Cb, x₀, hCb, hmain⟩ := topsFrame eps Co (2 * (620 * Co / eps + 1)) he
  refine ⟨Cb, max x₀ 16, hCb, ?_⟩
  intro B h hBe hx hn1 hn2 ho hk hp
  have hx16 : 16 ≤ B.sc.x := le_trans (le_max_right _ _) hx
  have hxx : x₀ ≤ B.sc.x := le_trans (le_max_left _ _) hx
  have hL := ltwo_le' B he he' hCo hx16 hk hp
  obtain ⟨TT, h1, h2, h3, h4⟩ := hmain B.sc.x hxx B.R.toFrame B.Ltwo
    (by simpa [hE, Ranks.n] using hn1) (by simpa [hE, Ranks.n] using hn2) ho hL Arith.bsH
    (fun a b => bsH_orb' a b)
    ((Finset.range ⌈B.sc.X'⌉₊).filter
      (fun p => p.Prime ∧ B.IsResidueClassZero p ∧ B.sc.x ^ (B.sc.eps / 4) ≤ (addOrderOf (h p) : ℝ)))
    h (fun p => Real.log p / p) (fun p => div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p))
    (by
      intro p hp'
      rw [Finset.mem_filter] at hp'
      rw [← hBe]
      exact hp'.2.2.2)
  have hd : dE eps B.sc.x = B.sc.delta1 := by simp [dE, Scale.delta1, hBe]
  have e1 : G.KG B.sc = KE eps := by simp [G.KG, KE, G.hG, hE, hBe]
  have e2 : G.rG B.sc = rE eps := by simp [G.rG, rE, e1]
  have e3 : G.hG B.sc = hE eps := by simp [G.hG, hE, hBe]
  refine ⟨TT, ?_, ?_, h3, ?_⟩
  · rw [← hd]
    exact h1
  · rw [← hd]
    exact h2
  · refine le_trans (le_of_eq ?_) (h4.trans (le_of_eq ?_))
    · apply Finset.sum_congr rfl
      intro p hpP
      rw [Finset.mem_filter] at hpP
      have hC0 : B.cls p = PrimeClass.inertClass := hpP.2.2.1
      have hst : Arith.Loc.stepP { B with TT := TT } (h p) p = h p := by
        simp [Arith.Loc.stepP, Arith.Base.IsSg, hC0]
      rw [hst]
      have hS : ∀ t, Arith.Loc.Good { B with TT := TT } (h p) (Arith.bsH (h p) t) ↔
          G.IsGoodOrbit (addOrderOf (h p)) {i | Arith.bsH (h p) t + (i : ℕ) • h p ∈ TT} B.Ltwo (KE eps)
            (rE eps) (dE eps B.sc.x) (hE eps) B.sc.x := by
        intro t
        simp only [Arith.Loc.Good, Arith.Loc.topsPos]
        have hLt : Arith.Base.Ltwo { B with TT := TT } = B.Ltwo := rfl
        rw [e1, e2, e3, hd, hLt]
      congr 2
      rw [← Set.ncard_coe_finset, Finset.coe_filter]
      congr 1
      ext t
      simp only [Set.mem_setOf_eq, hS t]
    · rw [hd, Ranks.n]
end UpperTheory.BernoulliSumsFrobeniusOrbits
