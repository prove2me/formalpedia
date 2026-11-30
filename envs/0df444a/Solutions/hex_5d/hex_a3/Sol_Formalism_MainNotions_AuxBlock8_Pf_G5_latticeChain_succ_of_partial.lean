-- Prove2me | solution 1 for Formalism.MainNotions.AuxBlock8.Pf.G5.latticeChain_succ_of_partial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:48:20.534397+00:00
-- url     : https://prove2.me/submissions/5d8c19cf-2099-4d85-89ae-8105c7598d84

import Definitions.hex_2b.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_SecondConstantNonneg
import Definitions.hex_3b.hex_40.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_LatticeChainSuccOfPartial
import Theorems.hex_30.hex_bc.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_mul_bound
import Theorems.hex_9e.hex_9b.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_sum_low
import Theorems.hex_69.hex_0d.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_sum_high
import Theorems.hex_18.hex_68.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_inWin_of_box
import Theorems.hex_1d.hex_6e.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_WReq_iff
import Theorems.hex_2c.hex_fe.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_cand_of_mem
import Theorems.hex_84.hex_67.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_dropI_nonneg
import Theorems.hex_77.hex_a5.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_io_le
import Theorems.hex_4d.hex_9e.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_lp_nonneg
import Theorems.hex_21.hex_58.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_mem_prB
import Theorems.hex_70.hex_b0.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_n_pos
import Theorems.hex_24.hex_ea.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_sum_ite_mem_le
import Theorems.hex_61.hex_15.Thm_Formalism_MainNotions_AuxBlock8_Pf_sc_one_lt_a
import Theorems.hex_64.hex_38.Thm_Formalism_MainNotions_AuxBlock8_Pf_sc_x_pos
import Theorems.hex_63.hex_75.Thm_P2M_Formalism_MainNotions_AuxBlock8_Pf_X__le_X___f0579b2763dc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf Formalism.MainNotions.AuxBlock8.Pf.G5
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.AuxBlock8.Pf.G5
theorem _root_.solution (X : Inst D L) (K : Consts) (hK : K.Nonneg) (P : ParameterChoice' D L) (C bo : ℝ) (hC : 0 ≤ C) (hbo : 0 ≤ bo)
    (hG : GainBoundAll X K C bo) (hSig0 : ∀ a b p, Cand D L K p → 0 ≤ Sig X K a b p) (h2 : adm2 D L X) (h3 : adm3 D L)
    (h4 : ArchimedeanSignatureMatching D L K) (N : PrimeSumNumericFacts D L K C bo) : PointsLemma D L X K := by
  classical
  intro a ha b hb hZZ
  have hW := inWin_of_box ha hb
  have hSig : ∀ p, Cand D L K p → 0 ≤ Sig X K a b p := fun p hp => hSig0 a b p hp
  have hXX := X'_le_X'' L.sc D.R.n (n_pos D)
  have h2' := h2.2
  unfold BTT at h2'
  unfold adm3 at h3
  have h4' := h4.2.2.2.2
  have T : Sets X K _ _ _ (fun p => ((D.host.TT.filter (fun t => ¬ Good X p (X.bs (stepP D p) t))).card : ℝ)) :=
    { hA3 := fun p hp hc hX ho => Finset.mem_filter.2 ⟨by
          unfold primesResidueBelow
          exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_ceil.2 (by linarith)), hp, by linarith, hc⟩, ho⟩
      hA4 := fun p hp hX hB => Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_ceil.2 hX), hp, hB⟩
      hPS := fun p hC => Finset.mem_filter.2 ⟨by
          unfold primesResidueBelow
          exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_ceil.2 hC.2.1), hC.1, hC.2.1, hC.2.2.1⟩, hC.2.2.2.1⟩
      hPSsub := fun p hp => by
          have h1 := (Finset.mem_filter.1 hp).1
          unfold primesResidueBelow at h1
          have h2 := (Finset.mem_filter.1 h1).2
          exact mem_prB.2 ⟨h2.1, h2.2.1⟩
      hbad := fun p _ => by
          have : (D.host.TT \ D.host.TT.filter (fun t => X.bs (stepP D p) t ∈ goodReps X p)) ⊆
              D.host.TT.filter (fun t => ¬ Good X p (X.bs (stepP D p) t)) := by
            intro t ht
            obtain ⟨ht1, ht2⟩ := Finset.mem_sdiff.1 ht
            refine Finset.mem_filter.2 ⟨ht1, fun hg => ht2 (Finset.mem_filter.2 ⟨ht1, ?_⟩)⟩
            unfold goodReps reps
            exact Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), hg⟩
          exact_mod_cast Finset.card_le_card this
      hbad0 := fun p => Nat.cast_nonneg _
      s3 := h3
      s4 := h4'
      s2 := h2' }
  refine ⟨?_, ?_⟩
  · intro S hS
    have hsplit := Finset.sum_filter_add_sum_filter_not S (fun p : ℕ => (p : ℝ) ≤ L.sc.X'' D.R.n)
      (fun p : ℕ => Real.log p * max 0 (Dfc X K a b p))
    have l1 := sum_low X K hK P C bo hC hbo hW (hG a b hW) hSig T hZZ N
      (S.filter (fun p : ℕ => (p : ℝ) ≤ L.sc.X'' D.R.n))
      (fun p hp => ⟨(hS p (Finset.mem_filter.1 hp).1).1, (hS p (Finset.mem_filter.1 hp).1).2, (Finset.mem_filter.1 hp).2⟩)
    have l2 := sum_high P X K C bo hW N (S.filter (fun p : ℕ => ¬ (p : ℝ) ≤ L.sc.X'' D.R.n))
      (fun p hp => not_le.1 (Finset.mem_filter.1 hp).2)
    have hMA : 0 ≤ (D.R.m : ℝ) * (D.host.TT.card : ℝ) * (L.sc.a / L.sc.x) := by
      have := sc_one_lt_a L.sc
      have := sc_x_pos L.sc
      positivity
    have e : 5 * (D.R.m : ℝ) * (D.host.TT.card : ℝ) * L.sc.a / L.sc.x =
        5 * ((D.R.m : ℝ) * (D.host.TT.card : ℝ) * (L.sc.a / L.sc.x)) := by ring
    rw [e]
    change ∑ p ∈ S, Real.log p * max 0 (Dfc X K a b p) ≤ _
    linarith
  · intro S _
    have hMa : 0 ≤ ((D.R.m : ℝ) * (D.host.TT.card : ℝ)) * L.sc.a := by
      have := sc_one_lt_a L.sc
      positivity
    refine le_trans (Finset.sum_le_sum (fun p _ => io_le X K hK P hW hSig p)) ?_
    rw [← Finset.sum_mul]
    have b8 : ∑ p ∈ S, (if p ∈ candF D L K then Real.log p / p * (2 * dropI X K a b p + 4 * Sig X K a b p) else 0) ≤
        L.sc.x ^ (-9 : ℝ) := by
      refine le_trans (sum_ite_mem_le (fun p : ℕ => Real.log p / p * (2 * dropI X K a b p + 4 * Sig X K a b p))
        (fun p hp => mul_nonneg (lp_nonneg p)
          (add_nonneg (mul_nonneg (by norm_num) (dropI_nonneg X K a b p))
            (mul_nonneg (by norm_num) (hSig p (cand_of_mem hp)))))) ?_
      exact (WReq_iff X K a b).1 hZZ
    exact mul_bound b8 hMa (le_of_eq (by ring))
end Formalism.MainNotions.AuxBlock8.Pf.G5
