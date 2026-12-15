-- Prove2me | solution 1 for SeqRankAgg.Optimality.ap_satisfies_a6_a8
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T02:35:32.634251+00:00
-- url     : https://prove2.me/submissions/aed3262e-711f-448e-8354-ead4e25bd4f1

import Mathlib
import Definitions.hex_cc.hex_fc.Def_SeqRankAgg_Optimality_Model

open MeasureTheory Filter
open scoped ENNReal
open SeqRankAgg.Optimality

lemma ap_numPairs_pos {m : ℕ} (hm : 1 ≤ m) : 0 < numPairs m := by
  unfold numPairs
  exact Fintype.card_pos_iff.mpr ⟨⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [Fin.lt_def]⟩⟩

lemma ap_tendsto_abslog :
    Tendsto (fun c : ℝ => |Real.log c|) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) atTop :=
  tendsto_abs_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero

theorem solution {m : ℕ} (hm : 1 ≤ m) (M : CompModel m)
    (ρ : (Fin m → ℝ) → ℝ≥0∞)
    (hA1 : A1 ρ) (hA2 : A2 ρ) (hA3 : A3 M ρ)
    (hA4 : A4 M ρ) (hA5 : A5 ρ) (hA7 : A7 M ρ)
    (θhat : (n : ℕ) → BanditAlgorithm.BanditHistory (numPairs m) n → (Fin m → ℝ))
    (hθhat : IsMLESelector M ρ θhat)
    (lamStar : (Fin m → ℝ) → Fin (numPairs m) → ℝ)
    (hLam : IsMaxMinSelector M ρ lamStar)
    (δ0 : ℝ) (hδ0 : 0 < δ0) (p : ℝ → ℝ)
    (hpLower : ∀ᶠ c in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      |Real.log c| ^ (-(1 / 2 : ℝ) + δ0) ≤ p c)
    (hpZero : Tendsto p (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0))
    (Afam : ℝ → BanditAlgorithm.BanditPolicy (numPairs m))
    (hgreedy : IsEpsGreedyFamily θhat lamStar p Afam) :
    A6 M ρ Afam ∧ A8 θhat lamStar Afam := by

  have hN : (0 : ℝ) < (numPairs m : ℝ) := by exact_mod_cast ap_numPairs_pos hm
  -- facts about lamStar on θhat
  have hlam : ∀ n h a, 0 ≤ lamStar (θhat n h) a := fun n h a =>
    ((hLam.2 _ ((hθhat.2 n h).1)).1).1 a
  have hlamsum : ∀ n h, ∑ a, lamStar (θhat n h) a = 1 := fun n h =>
    ((hLam.2 _ ((hθhat.2 n h).1)).1).2
  have hIoo : ∀ᶠ c in nhdsWithin (0 : ℝ) (Set.Ioi 0), c ∈ Set.Ioo (0 : ℝ) 1 :=
    Ioo_mem_nhdsGT (by norm_num)
  have hp1 : ∀ᶠ c in nhdsWithin (0 : ℝ) (Set.Ioi 0), p c ≤ 1 :=
    hpZero.eventually (ge_mem_nhds (by norm_num))
  have hp0 : ∀ᶠ c in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 ≤ p c := by
    filter_upwards [hpLower] with c hc
    exact le_trans (Real.rpow_nonneg (abs_nonneg _) _) hc
  refine ⟨?_, ?_⟩
  · set δ := min δ0 (1 / 2) / 2 with hδ
    have hδpos : 0 < δ := by positivity
    have hδle : δ ≤ 1 / 4 := by
      have := min_le_right δ0 (1 / 2 : ℝ); linarith
    have hδlt : δ < δ0 := by
      have := min_le_left δ0 (1 / 2 : ℝ); linarith
    refine ⟨δ, hδpos, ?_⟩
    have hL := ap_tendsto_abslog
    have hLpos : ∀ᶠ c in nhdsWithin (0 : ℝ) (Set.Ioi 0), 1 ≤ |Real.log c| :=
      hL.eventually (eventually_ge_atTop 1)
    have hbig : ∀ᶠ c in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        (numPairs m : ℝ) ≤ |Real.log c| ^ (δ0 - δ) :=
      ((tendsto_rpow_atTop (by linarith : 0 < δ0 - δ)).comp hL).eventually
        (eventually_ge_atTop _)
    have hsmall : ∀ᶠ c in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        |Real.log c| ^ (-(1 / 2 - δ)) ≤ 1 / (numPairs m : ℝ) := by
      have := (tendsto_rpow_neg_atTop (by linarith : 0 < 1 / 2 - δ)).comp hL
      exact this.eventually (ge_mem_nhds (by positivity))
    filter_upwards [hIoo, hp1, hpLower, hLpos, hbig, hsmall] with c hc hpc1 hpl hL1 hb hs
    intro θ _
    refine Filter.Eventually.of_forall (fun ω n a => ?_)
    have hLp : 0 < |Real.log c| := by linarith
    have hexp : (-(1 / 2 : ℝ) + δ) = -(1 / 2 - δ) := by ring
    cases n with
    | zero =>
      rw [(hgreedy c hc).1]
      apply ENNReal.ofReal_le_ofReal
      rw [hexp]; exact hs
    | succ n =>
      rw [(hgreedy c hc).2]
      apply ENNReal.ofReal_le_ofReal
      have h1 : 0 ≤ (1 - p c) * lamStar (θhat (n + 1)
          (BanditAlgorithm.banditTrajPrefix (numPairs m) (n + 1) ω)) a :=
        mul_nonneg (by linarith) (hlam _ _ _)
      have h2 : |Real.log c| ^ (-(1 / 2 : ℝ) + δ) ≤ p c / (numPairs m : ℝ) := by
        rw [le_div_iff₀ hN]
        have hsplit : |Real.log c| ^ (-(1 / 2 : ℝ) + δ0) =
            |Real.log c| ^ (-(1 / 2 : ℝ) + δ) * |Real.log c| ^ (δ0 - δ) := by
          rw [← Real.rpow_add hLp]; ring_nf
        calc |Real.log c| ^ (-(1 / 2 : ℝ) + δ) * (numPairs m : ℝ)
            ≤ |Real.log c| ^ (-(1 / 2 : ℝ) + δ) * |Real.log c| ^ (δ0 - δ) :=
              mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg (abs_nonneg _) _)
          _ = _ := hsplit.symm
          _ ≤ p c := hpl
      linarith
  · unfold A8
    have h2p : Tendsto (fun c => 2 * p c) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) := by
      simpa using hpZero.const_mul 2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2p ?_ ?_
    · exact Filter.Eventually.of_forall fun c =>
        Real.iSup_nonneg fun n => Real.iSup_nonneg fun h =>
          Finset.sum_nonneg fun a _ => abs_nonneg _
    · filter_upwards [hIoo, hp1, hp0] with c hc hpc1 hpc0
      apply Real.iSup_le _ (by linarith)
      intro n
      apply Real.iSup_le _ (by linarith)
      intro h
      have key : ∀ a, |lamStar (θhat (n + 1) h) a -
          ((Afam c).select (n + 1) h {a}).toReal| ≤
          p c * lamStar (θhat (n + 1) h) a + p c / (numPairs m : ℝ) := by
        intro a
        rw [(hgreedy c hc).2, ENNReal.toReal_ofReal (by
          have := hlam (n + 1) h a
          have : 0 ≤ (1 - p c) * lamStar (θhat (n + 1) h) a := mul_nonneg (by linarith) this
          have : 0 ≤ p c / (numPairs m : ℝ) := div_nonneg hpc0 hN.le
          linarith)]
        have e : lamStar (θhat (n + 1) h) a -
            (p c / (numPairs m : ℝ) + (1 - p c) * lamStar (θhat (n + 1) h) a) =
            p c * lamStar (θhat (n + 1) h) a - p c / (numPairs m : ℝ) := by ring
        rw [e]
        have := hlam (n + 1) h a
        have : 0 ≤ p c * lamStar (θhat (n + 1) h) a := mul_nonneg hpc0 this
        have : 0 ≤ p c / (numPairs m : ℝ) := div_nonneg hpc0 hN.le
        rw [abs_le]; constructor <;> linarith
      calc _ ≤ ∑ a : Fin (numPairs m), (p c * lamStar (θhat (n + 1) h) a + p c / (numPairs m : ℝ)) :=
            Finset.sum_le_sum fun a _ => key a
        _ = p c * ∑ a, lamStar (θhat (n + 1) h) a + (numPairs m : ℝ) * (p c / (numPairs m : ℝ)) := by
            rw [Finset.sum_add_distrib, Finset.mul_sum]; simp
        _ = 2 * p c := by rw [hlamsum]; field_simp; ring
