-- Prove2me | solution 1 for GlobalTheory.DGamPrimeToLevel.primesLarge_of_sizesUsed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T00:40:44.432127+00:00
-- url     : https://prove2.me/submissions/de65c48c-a911-41ec-bfbb-cc2e39869129

import Mathlib
import Definitions.hex_2f.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LatticeAutomorphismLcm
import Definitions.hex_82.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DGamCoprime
import Definitions.hex_a3.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PrimeLeSuccOfDvdMinkM
import Definitions.hex_dc.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIntSmulMem
import Definitions.hex_10.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardDvdSumTracePow
import Definitions.hex_5a.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimesLargeOfSizesUsed
import Theorems.hex_36.hex_e5.Thm_GlobalTheory_DGamPrimeToLevel_minkRank_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_b9.hex_38.Thm_GlobalTheory_DGamCoprime_one_le_b
import Theorems.hex_4d.hex_63.Thm_GlobalTheory_DGamCoprime_q_le_sqrt_b
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DGamPrimeToLevel
open Formalism.BasicNotions Formalism.MainNotions NumberField GlobalTheory.IndefiniteRowSideFullHecke.LatticeAutomorphismLcm
namespace GlobalTheory.DGamPrimeToLevel
theorem _root_.solution {D : D7} (L : SizeData₂ D) (h : SizesUsed L) : PrimesLarge D := by
  obtain ⟨⟨P⟩, hN, hT, hx⟩ := h
  have h0 := minkRank_le L hN hx
  have hq : minkRank D + 1 < D.host.q := by exact_mod_cast h0.trans_lt P.qd_pow.1
  have hd : minkRank D + 1 < D.host.d := by exact_mod_cast h0.trans_lt P.qd_pow.2
  have hC : SizeCond L := by
    have := P.condE_le
    unfold SizeCond szCond
    rw [Real.sqrt_eq_rpow]
    unfold LevelStarExponents.condE at this
    push_cast at this
    exact this
  have hs := GlobalTheory.DGamCoprime.q_le_sqrt_b L hC (by omega) (by omega)
  have hb := GlobalTheory.DGamCoprime.one_le_b L
  have hsb : Real.sqrt L.sc.b ≤ L.sc.b := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have hqb : (D.host.q : ℝ) ≤ L.sc.b := hs.trans hsb
  refine ⟨fun u => ?_, fun a => ?_, hq, hd⟩
  · have hm : (2 : ℝ) ≤ D.R.m := by exact_mod_cast D.R.two_le_m
    have h1 : L.sc.b ^ (1 : ℝ) ≤ L.sc.b ^ ((D.R.m : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le hb (by linarith)
    rw [Real.rpow_one] at h1
    have : (D.host.q : ℝ) ≤ ((D.mem u).A.T : ℝ) := hqb.trans (h1.trans (hT u))
    have : D.host.q ≤ (D.mem u).A.T := by exact_mod_cast this
    omega
  · obtain ⟨Y, hY, -, -, hg⟩ := P.g_Y
    have hk : (1 : ℝ) ≤ D.R.k := by
      have := D.R.m_add_three_le_k
      exact_mod_cast (show 1 ≤ D.R.k by omega)
    have h1 : L.sc.b ≤ (D.R.k : ℝ) * L.sc.b := by nlinarith
    have h2 : (D.R.k : ℝ) * L.sc.b ≤ ((D.R.k : ℝ) * L.sc.b) ^ 8 := le_self_pow₀ (hb.trans h1) (by norm_num)
    have : (D.host.q : ℝ) ≤ (D.host.g a : ℝ) := hqb.trans (h1.trans (h2.trans (hY.trans (hg a).1)))
    have : D.host.q ≤ D.host.g a := by exact_mod_cast this
    omega
end GlobalTheory.DGamPrimeToLevel
