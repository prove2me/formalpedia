-- Prove2me | solution 1 for GMCPBandit.Regret.shortlist_argmax_regret
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T08:12:34.780434+00:00
-- url     : https://prove2.me/submissions/c966faed-e33b-49c1-9397-100f3cd031dd

import Mathlib
import Definitions.hex_51.hex_81.Def_GMCPBandit_Regret_Model
import Definitions.hex_91.hex_76.Def_GMCPBandit_Regret_Algorithm

open MeasureTheory ProbabilityTheory

namespace GMCPBandit.Regret

end GMCPBandit.Regret

open GMCPBandit.Regret

theorem solution {K : ℕ} [NeZero K] (tb : ArgmaxRule K) (htb : IsArgmaxRule tb)
    (m r w e : Fin K → ℝ) (h : ℝ) (hr : ∀ k, |r k - m k| ≤ h / 4) (hw : ∀ k, |w k - m k| ≤ e k) :
    ∃ i, m i = (⨆ k, m k) ∧
      (⨆ k, m k) - m (tb w (Finset.univ.filter (fun i => (⨆ j, r j) - h / 2 ≤ r i))) ≤
        e i + e (tb w (Finset.univ.filter (fun i => (⨆ j, r j) - h / 2 ≤ r i))) := by
  classical
  obtain ⟨i0, -, hi0⟩ := Finset.exists_max_image Finset.univ m Finset.univ_nonempty
  have hsup : m i0 = ⨆ k, m k :=
    le_antisymm (le_ciSup (Finite.bddAbove_range m) i0) (ciSup_le fun k => hi0 k (Finset.mem_univ k))
  set Sh := Finset.univ.filter (fun i => (⨆ j, r j) - h / 2 ≤ r i) with hSh
  have hmem : i0 ∈ Sh := by
    rw [hSh, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have : (⨆ j, r j) ≤ r i0 + h / 2 := by
      refine ciSup_le fun k => ?_
      have h1 := (abs_le.mp (hr k)).2
      have h2 := (abs_le.mp (hr i0)).1
      have h3 := hi0 k (Finset.mem_univ k)
      linarith
    linarith
  obtain ⟨hjmem, hjmax⟩ := htb.1 w Sh ⟨i0, hmem⟩
  refine ⟨i0, hsup, ?_⟩
  rw [← hsup]
  have h1 := hjmax i0 hmem
  have h2 := (abs_le.mp (hw i0)).1
  have h3 := (abs_le.mp (hw (tb w Sh))).2
  linarith

