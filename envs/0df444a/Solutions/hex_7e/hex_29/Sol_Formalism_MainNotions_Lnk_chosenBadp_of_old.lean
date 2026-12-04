-- Prove2me | solution 1 for Formalism.MainNotions.Lnk.chosenBadp_of_old
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T11:00:16.018986+00:00
-- url     : https://prove2.me/submissions/753a1ce8-d92d-4ccb-bdcf-8781e97bd1bf

import Definitions.hex_07.hex_00.Def_Formalism_SharpRestriction_GlobalSchurBounds_PrvFOfFamilyTheoremTiesEventualIncidenceTransport
import Definitions.hex_59.hex_03.Def_Formalism_SharpRestriction_GlobalSchurBounds_WeightVectorSmallSharesSeven
import Definitions.hex_3f.hex_94.Def_Formalism_SharpRestriction_GlobalSchurBounds_LossesSmallShares
import Theorems.hex_5d.hex_3c.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_b0
import Theorems.hex_89.hex_24.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_n1
import Theorems.hex_a3.hex_da.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_x1__a3dada
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le
import Theorems.hex_9a.hex_3a.Thm_Formalism_MainNotions_Lnk_ev_le_rpow
import Theorems.hex_72.hex_7d.Thm_Formalism_MainNotions_Lnk_fam_eps_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Lnk
open Formalism.BasicNotions Formalism.D5 Formalism.FrobeniusOrbits Formalism.LFunctionChainParameters.LHost Formalism.RankGapBounds.WeightedMeanData Formalism.LFunctionChainParameters.WeightedSlopeBounds Formalism.LFunctionChainParameters.characterSumData Formalism.LFunctionChainParameters.ThickSetMeanBounds
  Formalism.LFunctionChainParameters.LErr Formalism.LFunctionChainParameters.LChain
variable {eps : ℝ}
namespace Formalism.MainNotions.Lnk
theorem _root_.solution (Fm : FamP eps) (Cb : ℝ) (hCb : 0 ≤ Cb) (cTT : ChosenTT Fm) (cBad : ChosenBad Fm Cb) :
    ChosenBadp Fm := by
  have heps := fam_eps_pos Fm
  obtain ⟨a0, cTT⟩ := cTT
  obtain ⟨a1, cBad⟩ := cBad
  obtain ⟨a2, -, h2⟩ := ev_le_rpow (2 * eps / 3) (by positivity) (16 * Cb)
  refine ⟨Fm.x1 + 1 + |a0| + |a1| + |a2|, fun x hx i => ?_⟩
  have hpos := Fm.one_lt_family_threshold
  have n0 := abs_nonneg a0
  have n1 := abs_nonneg a1
  have n2 := abs_nonneg a2
  have hx1 : Fm.x1 < x := by linarith
  have hx0 : 0 < x := by linarith
  have hone : 1 ≤ x := by linarith
  have b0 : x ≥ a0 := by linarith [le_abs_self a0]
  have b1 : x ≥ a1 := by linarith [le_abs_self a1]
  have b2 : a2 ≤ x := by linarith [le_abs_self a2]
  have hsx := Fm.L_x x i hx1
  have hse := Fm.L_eps x i
  have hT := (cTT x b0 i).1
  have hB := cBad x b1 i
  unfold ChBad_at at hB
  unfold ChBadp_at
  have hX' : (Fm.L x i).sc.X' = Real.exp (x ^ (eps / 3)) := by
    show Real.exp ((Fm.L x i).sc.x ^ ((Fm.L x i).sc.eps / 3)) = _
    rw [hsx, hse]
  have hXone : 1 ≤ (Fm.L x i).sc.X' := by
    rw [hX']; exact Real.one_le_exp (Real.rpow_nonneg hx0.le _)
  have hM := Formalism.L2.GlobalTheoryTheory.Places.mertens (Fm.L x i).sc.X' hXone
  have hsub : ∑ p ∈ largeOrderResiduePrimes (Fm.L x i), Real.log p / p ≤
      ∑ p ∈ (Finset.range ⌈(Fm.L x i).sc.X'⌉₊).filter Nat.Prime, Real.log p / p := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      unfold largeOrderResiduePrimes at hp
      obtain ⟨h1, h2, -⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨h1, h2⟩
    · intro p _ _
      exact div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)
  have hS : ∑ p ∈ largeOrderResiduePrimes (Fm.L x i), Real.log p / p ≤ 2 * x ^ (eps / 3) := by
    refine le_trans hsub (le_trans hM ?_)
    rw [hX', Real.log_exp]
  rw [hsx] at hB
  rw [hsx, hse]
  have hx2 : 0 ≤ x ^ (-2 : ℝ) := Real.rpow_nonneg hx0.le _
  have hdn : (Fm.L x i).sc.delta1 * (Fm.D x i).R.n ≤ 2 * ((Fm.D x i).host.TT.card : ℝ) := by linarith
  have hdn0 : 0 ≤ (Fm.L x i).sc.delta1 * (Fm.D x i).R.n := by
    have : 0 ≤ (Fm.L x i).sc.delta1 := by unfold Scale.delta1; exact Real.rpow_nonneg (by rw [hsx]; exact hx0.le) _
    exact mul_nonneg this (Nat.cast_nonneg _)
  have hc0 : (0 : ℝ) ≤ ((Fm.D x i).host.TT.card : ℝ) := Nat.cast_nonneg _
  have hx3 : 0 ≤ x ^ (eps / 3) := Real.rpow_nonneg hx0.le _
  have hS0 : 0 ≤ ∑ p ∈ largeOrderResiduePrimes (Fm.L x i), Real.log p / p :=
    Finset.sum_nonneg (fun p _ => div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p))
  have step : 4 * (Cb * x ^ (-2 : ℝ)) * (Fm.L x i).sc.delta1 * (Fm.D x i).R.n *
      ∑ p ∈ largeOrderResiduePrimes (Fm.L x i), Real.log p / p ≤
      ((Fm.D x i).host.TT.card : ℝ) * (x ^ (-2 : ℝ) * ((16 * Cb) * x ^ (eps / 3))) := by
    have e1 : 4 * (Cb * x ^ (-2 : ℝ)) * (Fm.L x i).sc.delta1 * (Fm.D x i).R.n *
        ∑ p ∈ largeOrderResiduePrimes (Fm.L x i), Real.log p / p =
        (4 * Cb * x ^ (-2 : ℝ)) * (((Fm.L x i).sc.delta1 * (Fm.D x i).R.n) *
          ∑ p ∈ largeOrderResiduePrimes (Fm.L x i), Real.log p / p) := by ring
    have e2 : ((Fm.L x i).sc.delta1 * (Fm.D x i).R.n) * ∑ p ∈ largeOrderResiduePrimes (Fm.L x i), Real.log p / p ≤
        (2 * ((Fm.D x i).host.TT.card : ℝ)) * (2 * x ^ (eps / 3)) :=
      mul_le_mul hdn hS hS0 (by linarith)
    rw [e1]
    calc (4 * Cb * x ^ (-2 : ℝ)) * (((Fm.L x i).sc.delta1 * (Fm.D x i).R.n) *
          ∑ p ∈ largeOrderResiduePrimes (Fm.L x i), Real.log p / p)
        ≤ (4 * Cb * x ^ (-2 : ℝ)) * ((2 * ((Fm.D x i).host.TT.card : ℝ)) * (2 * x ^ (eps / 3))) :=
          mul_le_mul_of_nonneg_left e2 (by positivity)
      _ = _ := by ring
  have hfin : x ^ (-2 : ℝ) * ((16 * Cb) * x ^ (eps / 3)) ≤ x ^ (-2 + eps) := by
    have h3 : (16 * Cb) * x ^ (eps / 3) ≤ x ^ (2 * eps / 3) * x ^ (eps / 3) :=
      mul_le_mul_of_nonneg_right (h2 x b2) hx3
    rw [← Real.rpow_add hx0] at h3
    have h4 : 2 * eps / 3 + eps / 3 = eps := by ring
    rw [h4] at h3
    calc x ^ (-2 : ℝ) * ((16 * Cb) * x ^ (eps / 3)) ≤ x ^ (-2 : ℝ) * x ^ eps := mul_le_mul_of_nonneg_left h3 hx2
      _ = x ^ (-2 + eps) := (Real.rpow_add hx0 _ _).symm
  exact le_trans hB (le_trans step (mul_le_mul_of_nonneg_left hfin hc0))
end Formalism.MainNotions.Lnk
