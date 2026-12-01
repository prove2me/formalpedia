-- Prove2me | solution 1 for GraphAlignment.Possible.theorem_2_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T21:59:22.25231+00:00
-- url     : https://prove2.me/submissions/acc1514b-0c15-4f82-81bb-a4b31a646683

import Mathlib
import Definitions.hex_26.hex_1a.Def_GraphAlignment_Possible_Setting
import Theorems.hex_d6.hex_bb.Thm_GraphAlignment_Possible_proposition_4_2
import Theorems.hex_6f.hex_7b.Thm_GraphAlignment_Possible_proposition_4_4

namespace GraphAlignment.Possible

open Filter Topology

lemma pLaw_nonneg' (q s : ℝ) (hq : 0 ≤ q) (hqs : q < s) (hs : s ≤ 1) (x : Bool × Bool) :
    0 ≤ pLaw q s x := by
  rcases x with ⟨_ | _, _ | _⟩ <;> simp [pLaw] <;> nlinarith

lemma pLaw_sum' (q s : ℝ) : ∑ x : Bool × Bool, pLaw q s x = 1 := by
  simp [Fintype.sum_prod_type, pLaw]; ring

lemma cfgProb_nonneg' {n : ℕ} (q s : ℝ) (hq : 0 ≤ q) (hqs : q < s) (hs : s ≤ 1) (ω : Config n) :
    0 ≤ cfgProb q s ω :=
  Finset.prod_nonneg fun e _ => pLaw_nonneg' q s hq hqs hs (ω e)

lemma cfgProb_sum' {n : ℕ} (q s : ℝ) : ∑ ω : Config n, cfgProb q s ω = 1 := by
  classical
  unfold cfgProb
  rw [← Fintype.prod_sum (fun _ x => pLaw q s x)]
  simp [pLaw_sum']

lemma prob_le_one' {n : ℕ} (q s : ℝ) (hq : 0 ≤ q) (hqs : q < s) (hs : s ≤ 1)
    (E : Config n → Prop) : prob q s E ≤ 1 := by
  classical
  unfold prob
  calc ∑ ω, cfgProb q s ω * (if E ω then 1 else 0) ≤ ∑ ω : Config n, cfgProb q s ω := by
        gcongr with ω
        have := cfgProb_nonneg' q s hq hqs hs ω
        split_ifs <;> nlinarith
    _ = 1 := cfgProb_sum' q s

lemma prob_inter_ge' {n : ℕ} (q s : ℝ) (hq : 0 ≤ q) (hqs : q < s) (hs : s ≤ 1)
    (E F G : Config n → Prop) (hG : ∀ ω, E ω → F ω → G ω) :
    prob q s E + prob q s F - 1 ≤ prob q s G := by
  classical
  have hsum := cfgProb_sum' (n := n) q s
  unfold prob
  have : ∑ ω, cfgProb q s ω * (if E ω then (1:ℝ) else 0) + ∑ ω, cfgProb q s ω * (if F ω then 1 else 0)
      - ∑ ω : Config n, cfgProb q s ω ≤ ∑ ω, cfgProb q s ω * (if G ω then 1 else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    gcongr with ω
    have := cfgProb_nonneg' q s hq hqs hs ω
    have h := hG ω
    by_cases hE : E ω <;> by_cases hF : F ω <;> by_cases hGω : G ω <;> simp_all
  linarith

end GraphAlignment.Possible

open GraphAlignment.Possible Filter Topology

theorem solution (α : ℝ) (hα : 0 < α ∧ α < 1) (q s : ℕ → ℝ)
    (hqs : ∀ n, 0 ≤ q n ∧ q n < s n ∧ s n ≤ 1)
    (h6 : ∃ βe > 0, ∃ γe > 0, ∀ᶠ n : ℕ in atTop, Cond6 α βe γe n (q n) (s n)) :
    ∃ alg : ∀ n : ℕ, Obs n → Equiv.Perm (Fin n),
      ∀ πstar : ∀ n : ℕ, Equiv.Perm (Fin n),
        Tendsto (fun n : ℕ => prob (q n) (s n)
            (fun ω : Config n => α ≤ overlap (alg n (A ω, B (πstar n) ω)) (πstar n)))
          atTop (𝓝 1) := by
  classical
  refine ⟨fun n o => if h : ∃ π, good n (q n) (s n) α o.1 o.2 π then h.choose else 1, ?_⟩
  intro πstar
  obtain ⟨βe, hβe, γe, hγe, h6'⟩ := h6
  have h42 := proposition_4_2 α hα q s hqs ⟨βe, hβe, γe, hγe, h6'⟩ πstar
  have h44 := proposition_4_4 α βe γe hα hβe hγe q s hqs h6' πstar
  have hlow := (h42.add h44).sub_const 1
  simp only [show (1 : ℝ) + 1 - 1 = 1 by norm_num] at hlow
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds ?_ ?_
  · intro n
    obtain ⟨h0, h1, h2⟩ := hqs n
    apply prob_inter_ge' (q n) (s n) h0 h1 h2
    intro ω hg hall
    have hex : ∃ π, good n (q n) (s n) α (A ω) (B (πstar n) ω) π := ⟨πstar n, hg⟩
    simp only [dif_pos hex]
    exact (hall _ hex.choose_spec).le
  · intro n
    obtain ⟨h0, h1, h2⟩ := hqs n
    exact prob_le_one' (q n) (s n) h0 h1 h2 _

