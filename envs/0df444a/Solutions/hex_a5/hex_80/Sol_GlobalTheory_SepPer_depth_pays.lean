-- Prove2me | solution 1 for GlobalTheory.SepPer.depth_pays
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-08T00:02:41.426973+00:00
-- url     : https://prove2.me/submissions/c2062202-df97-4e43-ba9b-94f47c2181cd

import Mathlib
import Definitions.hex_f6.hex_16.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_DepthPays
import Definitions.hex_29.hex_b9.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_SevenLogLeLOfPowerBound
import Definitions.hex_5b.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GridDepthPaysEveryLoss
import Theorems.hex_27.hex_25.Thm_GlobalTheory_SepPer_leastSplitAuxiliaryPrime_pow_depth_le_absNorm_modulus
import Theorems.hex_fc.hex_e5.Thm_GlobalTheory_SepPer_losses_le
import Theorems.hex_60.hex_cb.Thm_GlobalTheory_SepPer_pays_of_log
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_cb.hex_5d.Thm_Formalism_MainNotions_Lnk_card_Tau
import Theorems.hex_c0.hex_06.Thm_Formalism_MainNotions_flipTwoThree_two_le_rdE
import Theorems.hex_10.hex_b6.Thm_GlobalTheory_ChiGrid_leastSplitAuxiliaryPrimeThetaChain_spec
import Theorems.hex_e6.hex_79.Thm_GlobalTheory_ChiGrid_sizeP_lt
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
import Theorems.hex_2d.hex_95.Thm_GlobalTheory_Mem_card_Tau
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.Grow
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus Cols SizeRows)
open GlobalTheory.ChainFr GlobalTheory.SepRows GlobalTheory.SepPer Matrix
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.SepPer
namespace GlobalTheory.SepPer
theorem _root_.solution : DepthPays := by
  intro C hC ε CF hCF
  refine ⟨C + 1, fun D large₂ _ hx hS T L μ0 _ G W M _ => ?_⟩
  show Pays D (loss D C large₂.sc.b) (Ideal.absNorm G.modul)
  obtain ⟨-, -, -, hm44, hk, hb, -, hg, -, hrd1, hrd2, -, -, -⟩ := hS

  have hfR : Fintype.card D.what₂.Tau = D.R.f := D.what₂.card_Tau
  have hfk : D.R.f ≤ D.R.k := by unfold Ranks.f Ranks.n; exact D.R.f_le_k
  have hmf : D.R.m ≤ D.R.f := by unfold Ranks.f Ranks.n; exact D.R.m_le_f
  have hrk : D.R.r + 1 = D.R.k + D.R.m := by have := D.R.two_le_m; unfold Ranks.r; omega
  have hf1 : 1 ≤ D.R.f := by unfold Ranks.f Ranks.n; have := And.intro (Nat.one_le_two_pow (n := D.R.e)) (show 0 < D.R.ord by positivity); omega
  have hfn : (D.R.f : ℝ) ≤ (D.R.r : ℝ) + 1 := by
    have : D.R.f ≤ D.R.r + 1 := by omega
    exact_mod_cast this
  have hmn : (D.R.m : ℝ) ≤ (D.R.r : ℝ) + 1 := by
    have : D.R.m ≤ D.R.r + 1 := by omega
    exact_mod_cast this
  have hkn : (D.R.k : ℝ) ≤ (D.R.r : ℝ) + 1 := by
    have : D.R.k ≤ D.R.r + 1 := by omega
    exact_mod_cast this
  have hr1 : (1 : ℝ) ≤ D.R.r := by
    have : 1 ≤ D.R.r := by omega
    exact_mod_cast this
  have hf1' : (1 : ℝ) ≤ D.R.f := by exact_mod_cast hf1
  have hm44' : (44 : ℝ) ≤ D.R.m := by exact_mod_cast hm44

  have hlogb : Real.log large₂.sc.b = large₂.sc.L := Real.log_exp _
  have hb0 : 0 < large₂.sc.b := Real.exp_pos _
  have hL : 1 ≤ large₂.sc.L := by
    have hd : 1 ≤ D.host.d := by have := D.host.qd_big.2; omega
    have hN1 : 1 ≤ D.R.N D.R.m := by unfold Ranks.N; omega
    have h1 : 1 ≤ D.R.f * D.R.N D.R.m ^ 2 * D.host.d :=
      Nat.one_le_iff_ne_zero.2 (by positivity)
    have h2 : 44 ≤ D.R.m * (D.R.f * D.R.N D.R.m ^ 2 * D.host.d) :=
      hm44.trans (Nat.le_mul_of_pos_right _ h1)
    have h3 : (44 : ℝ) ≤ (D.R.m : ℝ) * D.R.f * (D.R.N D.R.m : ℝ) ^ 2 * D.host.d := by
      have : ((D.R.m * (D.R.f * D.R.N D.R.m ^ 2 * D.host.d) : ℕ) : ℝ) =
          (D.R.m : ℝ) * D.R.f * (D.R.N D.R.m : ℝ) ^ 2 * D.host.d := by push_cast; ring
      rw [← this]; exact_mod_cast h2
    have h4 : Real.exp 1 < Real.exp large₂.sc.L := by
      have h5 := Real.exp_one_lt_d9
      have e : Real.exp large₂.sc.L = large₂.sc.b := rfl
      rw [e]; linarith only [h5, h3, hb]
    exact (Real.exp_lt_exp.1 h4).le

  have hrd2' : (2 : ℝ) ≤ D.host.rdE := Formalism.MainNotions.flipTwoThree.two_le_rdE D.host
  have hlrd : 1 / 2 ≤ Real.log D.host.rdE := by
    have h1 := Real.log_le_log (by norm_num) hrd2'
    have h2 := Real.log_two_gt_d9
    linarith only [h1, h2]

  have hkC : C + 1 ≤ (D.R.k : ℝ) := by
    have a1 : (44 : ℝ) ≤ (D.R.m : ℝ) ^ 3 := hm44'.trans (le_self_pow₀ (by linarith) (by norm_num))
    have a2 : 1 ≤ (D.R.m : ℝ) ^ 3 * large₂.sc.L * Real.log D.host.rdE := by
      have b1 : (D.R.m : ℝ) ^ 3 * large₂.sc.L ≥ 44 := by nlinarith only [a1, hL]
      nlinarith only [b1, hlrd]
    have hx1 : C + 1 ≤ large₂.sc.x := hx
    have hx2 : large₂.sc.x ≤ large₂.sc.x ^ 2 := by nlinarith only [hx1, hC]
    have a3 : large₂.sc.x ^ 2 * 1 ≤ large₂.sc.x ^ 2 * ((D.R.m : ℝ) ^ 3 * large₂.sc.L * Real.log D.host.rdE) :=
      mul_le_mul_of_nonneg_left a2 (by positivity)
    have e : large₂.sc.x ^ 2 * ((D.R.m : ℝ) ^ 3 * large₂.sc.L * Real.log D.host.rdE) =
        large₂.sc.x ^ 2 * (D.R.m : ℝ) ^ 3 * large₂.sc.L * Real.log D.host.rdE := by ring
    linarith only [hx1, hx2, a3, e, hk]

  have hNat := leastSplitAuxiliaryPrime_pow_depth_le_absNorm_modulus G.pl (⟨1, CF, large₂.sc.b⟩ : Consts)
  have hq1 : (1 : ℝ) < q0 D := by exact_mod_cast (leastSplitAuxiliaryPrimeThetaChain_spec D).1.one_lt
  have hNq : ((q0 D : ℝ)) ^ depth0 D CF large₂.sc.b ≤ (Ideal.absNorm G.modul : ℝ) := by exact_mod_cast hNat
  have hN0 : 0 < (Ideal.absNorm G.modul : ℝ) := lt_of_lt_of_le (pow_pos (by linarith) _) hNq
  have hlogN : sizeP D CF large₂.sc.b < Real.log (Ideal.absNorm G.modul : ℝ) := by
    have h1 := Real.log_le_log (pow_pos (by linarith) _) hNq
    rw [Real.log_pow] at h1
    linarith only [h1, sizeP_lt D CF large₂.sc.b]

  have hP : CF * (D.R.f : ℝ) ^ 2 * ((D.R.r : ℝ) + 1) ^ 6 * large₂.sc.L ≤ sizeP D CF large₂.sc.b := by
    unfold sizeP nRk
    push_cast
    have hZ : 1 ≤ ((D.R.r : ℝ) + 1) * (D.host.g 0 : ℝ) * (D.host.g 1 : ℝ) * (D.host.pde : ℝ) * (D.host.pde' : ℝ) *
        |(discr D.host.E : ℝ)| := by
      have g0 : (1 : ℝ) ≤ D.host.g 0 := by exact_mod_cast (D.host.g_prime 0).one_lt.le
      have g1 : (1 : ℝ) ≤ D.host.g 1 := by exact_mod_cast (D.host.g_prime 1).one_lt.le
      have p0 : (1 : ℝ) ≤ D.host.pde := by exact_mod_cast D.host.pde_prime.one_lt.le
      have p1 : (1 : ℝ) ≤ D.host.pde' := by exact_mod_cast D.host.pde'_prime.one_lt.le
      have dd : (1 : ℝ) ≤ |(discr D.host.E : ℝ)| := by
        have h : (1 : ℤ) ≤ |discr D.host.E| := Int.one_le_abs (discr_ne_zero _)
        rw [← Int.cast_abs]; exact_mod_cast h
      have n1 : (1 : ℝ) ≤ (D.R.r : ℝ) + 1 := by linarith
      have := one_le_mul_of_one_le_of_one_le n1 g0
      have := one_le_mul_of_one_le_of_one_le this g1
      have := one_le_mul_of_one_le_of_one_le this p0
      have := one_le_mul_of_one_le_of_one_le this p1
      exact one_le_mul_of_one_le_of_one_le this dd
    have hle : large₂.sc.b ≤ large₂.sc.b * ((D.R.r : ℝ) + 1) * (D.host.g 0 : ℝ) * (D.host.g 1 : ℝ) * (D.host.pde : ℝ) *
        (D.host.pde' : ℝ) * |(discr D.host.E : ℝ)| := by
      have h6 := mul_le_mul_of_nonneg_left hZ hb0.le
      have e : large₂.sc.b * (((D.R.r : ℝ) + 1) * (D.host.g 0 : ℝ) * (D.host.g 1 : ℝ) * (D.host.pde : ℝ) * (D.host.pde' : ℝ) *
        |(discr D.host.E : ℝ)|) = large₂.sc.b * ((D.R.r : ℝ) + 1) * (D.host.g 0 : ℝ) * (D.host.g 1 : ℝ) * (D.host.pde : ℝ) *
        (D.host.pde' : ℝ) * |(discr D.host.E : ℝ)| := by ring
      linarith only [h6, e]
    have hlog := Real.log_le_log hb0 hle
    rw [hlogb] at hlog
    have hpos : 0 ≤ CF * (D.R.f : ℝ) ^ 2 * ((D.R.r : ℝ) + 1) ^ 6 := by positivity
    exact mul_le_mul_of_nonneg_left hlog hpos

  have hG : Real.log ((D.host.g 0 * D.host.g 1 : ℕ) : ℝ) ≤ 20 * large₂.sc.L := by
    push_cast
    rw [Real.log_mul (by exact_mod_cast (D.host.g_prime 0).ne_zero) (by exact_mod_cast (D.host.g_prime 1).ne_zero)]
    linarith only [hg 0, hg 1, hL]
  have hY1 : 1 ≤ (D.R.r : ℝ) ^ 2 * (D.R.f : ℝ) := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hr1) hf1'
  have hG1 : (1 : ℝ) ≤ ((D.host.g 0 * D.host.g 1 : ℕ) : ℝ) := by
    have : 1 ≤ D.host.g 0 * D.host.g 1 := Nat.one_le_iff_ne_zero.2
      (mul_ne_zero (D.host.g_prime 0).ne_zero (D.host.g_prime 1).ne_zero)
    exact_mod_cast this
  have hrdisc : rdisc D = D.host.rdE := rfl
  have hlY : Real.log ((D.R.r : ℝ) ^ 2 * (D.R.f : ℝ) * ((D.host.g 0 * D.host.g 1 : ℕ) : ℝ) * rdisc D) ≤
      ((D.R.r : ℝ) + 1) ^ 3 + 21 * large₂.sc.L := by
    rw [hrdisc, Real.log_mul (by positivity) (ne_of_gt (by linarith only [hrd2'])), Real.log_mul (by positivity) (ne_of_gt (by linarith only [hG1]))]
    have h1 : Real.log ((D.R.r : ℝ) ^ 2 * (D.R.f : ℝ)) ≤ ((D.R.r : ℝ) + 1) ^ 3 := by
      have := Real.log_le_sub_one_of_pos (x := (D.R.r : ℝ) ^ 2 * (D.R.f : ℝ)) (by positivity)
      have h2 : (D.R.r : ℝ) ^ 2 * (D.R.f : ℝ) ≤ ((D.R.r : ℝ) + 1) ^ 2 * ((D.R.r : ℝ) + 1) :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith only) 2) hfn (by positivity) (by positivity)
      have e : ((D.R.r : ℝ) + 1) ^ 2 * ((D.R.r : ℝ) + 1) = ((D.R.r : ℝ) + 1) ^ 3 := by ring
      linarith only [this, h2, e]
    have h3 : Real.log D.host.rdE ≤ large₂.sc.L := by linarith only [hrd1, hrd2, hL]
    linarith only [h1, h3, hG]

  unfold Pays loss
  rw [hfR, hlogb]
  apply pays_of_log (by positivity) (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hY1 hG1) (by rw [hrdisc]; linarith only [hrd2'])) (by positivity) (by omega) hN0
  exact losses_le hC hCF hf1' (hkC.trans hkn) (by positivity) hmn hL hlY hP hlogN
end GlobalTheory.SepPer
