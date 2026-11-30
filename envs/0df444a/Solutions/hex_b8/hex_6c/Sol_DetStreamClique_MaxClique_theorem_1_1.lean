-- Prove2me | solution 1 for DetStreamClique.MaxClique.theorem_1_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:06:44.988046+00:00
-- url     : https://prove2.me/submissions/9a3f0f4f-e5f6-4238-81b2-360203fd920c

import Mathlib
import Definitions.hex_05.hex_0b.Def_DetStreamClique_MaxClique_Graphs
import Definitions.hex_8e.hex_d6.Def_DetStreamClique_MaxClique_HardInstance
import Theorems.hex_af.hex_ff.Thm_DetStreamClique_MaxClique_fact_1
import Theorems.hex_8b.hex_f9.Thm_DetStreamClique_MaxClique_lemma_3_10
import Theorems.hex_99.hex_77.Thm_DetStreamClique_MaxClique_lemma_3_16
import Theorems.hex_b5.hex_74.Thm_DetStreamClique_MaxClique_Counting_core_sum_le
import Theorems.hex_1d.hex_32.Thm_DetStreamClique_MaxClique_Counting_output_card_le
import Theorems.hex_a6.hex_f1.Thm_DetStreamClique_MaxClique_Counting_exists_ramsey_graph

open scoped Classical BigOperators

namespace DetStreamClique.MaxClique.MainAux

open DetStreamClique.MaxClique

lemma inducedEdges_le {n : ℕ} (G : Graph n) (U : Finset (Fin n)) : inducedEdges G U ≤ G := by
  intro u v h; exact h.1

lemma aliceGraph_le {n ℓ k : ℕ} {B : BlockSystem n ℓ k} (G : Graph n) (A : Tuple B) :
    aliceGraph G A ≤ G := by
  unfold aliceGraph
  exact iSup_le fun i => inducedEdges_le G _

lemma edgeDisjoint_of_le {n : ℕ} {G A B : Graph n} (hA : A ≤ G) (hB : B ≤ Gᶜ) :
    EdgeDisjoint A B := by
  unfold EdgeDisjoint
  rw [Set.disjoint_left]
  intro e heA heB
  induction e using Sym2.ind with
  | h u v =>
    have h1 : G.Adj u v := hA heA
    have h2 : Gᶜ.Adj u v := hB heB
    exact (SimpleGraph.compl_adj G u v).1 h2 |>.2 h1

/-- arithmetic finish -/
lemma final_arith (c₀ n2 ℓ x b k cc s : ℝ) (hc₀ : 0 < c₀) (hn2 : 0 ≤ n2) (hx : 1 ≤ x)
    (hb1 : 1 ≤ b) (hbx : b ≤ x) (hk : 9 * x - 1 ≤ k) (hℓ : c₀ * n2 / b ^ 2 ≤ ℓ)
    (hcore : k - 6 * x ≤ cc) (hs : ℓ * cc ≤ s) :
    c₀ * n2 / x ≤ s := by
  have hb0 : 0 < b := by linarith
  have hx0 : 0 < x := by linarith
  have hℓ0 : 0 ≤ ℓ := le_trans (by positivity) hℓ
  have hcc : x ≤ cc := by linarith
  have h1 : ℓ * x ≤ s := le_trans (mul_le_mul_of_nonneg_left hcc hℓ0) hs
  have h2 : c₀ * n2 / b ^ 2 * x ≤ ℓ * x := mul_le_mul_of_nonneg_right hℓ hx0.le
  have h3 : c₀ * n2 / x ≤ c₀ * n2 / b ^ 2 * x := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hx0 (by positivity)]
    have : b ^ 2 ≤ x * x := by nlinarith
    have hcn : 0 ≤ c₀ * n2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left this hcn]
  linarith

end DetStreamClique.MaxClique.MainAux

open DetStreamClique.MaxClique DetStreamClique.MaxClique.MainAux in
theorem solution :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, 2 ≤ N ∧
      ∀ n : ℕ, N ≤ n → ∀ β : ℝ, 1 ≤ β →
        β ≤ Real.sqrt (n : ℝ) / (36 * Real.logb 2 (n : ℝ)) →
        ∀ (S : Type) [Fintype S]
          (a : StreamingMachine (Edge n) (Finset (Fin n)) S) (s : ℕ),
          FitsBits S s → StreamCorrect a β →
          c * (n : ℝ)^2 / (β * Real.logb 2 (n : ℝ)) ≤ (s : ℝ) := by
  obtain ⟨c₀, C₀, hc₀, hC₀, N₀, hN₀, hpack⟩ := lemma_3_10
  refine ⟨c₀, hc₀, N₀, hN₀, ?_⟩
  intro n hn β hβ hβle S _ a s hbits hcorr
  have hn2 : 2 ≤ n := le_trans hN₀ hn
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  set L := Real.logb 2 (n : ℝ) with hL
  have hL1 : 1 ≤ L := by
    rw [hL, Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]
    simpa using hnR
  have hL0 : 0 < L := by linarith
  set x := β * L with hx
  have hx1 : 1 ≤ x := by rw [hx]; nlinarith
  have hxle : x ≤ Real.sqrt (n : ℝ) / 36 := by
    rw [hx]
    have := (le_div_iff₀ (by positivity : (0:ℝ) < 36 * L)).1 hβle
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 36)]
    nlinarith
  -- gadget parameter
  set k : ℕ := ⌊9 * x⌋₊ with hk
  have hkle : (k : ℝ) ≤ 9 * x := Nat.floor_le (by linarith)
  have hkge : 9 * x - 1 ≤ (k : ℝ) := by
    have := Nat.lt_floor_add_one (9 * x); rw [← hk] at this; linarith
  have hk9 : 9 ≤ k := by
    rw [hk]; apply Nat.le_floor; push_cast; linarith
  set b : ℝ := (k : ℝ) / 9 with hb
  have hb1 : 1 ≤ b := by
    rw [hb, le_div_iff₀ (by norm_num)]; exact_mod_cast (by omega : 9 ≤ k)
  have hbx : b ≤ x := by rw [hb, div_le_iff₀ (by norm_num)]; linarith
  have hbsq : b ≤ Real.sqrt (n : ℝ) / 36 := le_trans hbx hxle
  obtain ⟨ℓ, Bk, hcard, hover, hℓlow, -⟩ :=
    hpack n hn b hb1 hbsq ⟨2 * k, by rw [hb]; push_cast; ring⟩
  have hcard' : ∀ i, (Bk i).card = 2 * k := by
    intro i
    have := hcard i
    rw [hb] at this
    have h2 : ((Bk i).card : ℝ) = ((2 * k : ℕ) : ℝ) := by rw [this]; push_cast; ring
    exact_mod_cast h2
  let BS : BlockSystem n ℓ k := ⟨Bk, hcard', hover⟩
  -- protocol
  obtain ⟨π, hπ, hπbits⟩ := fact_1 a β hβ s hbits hcorr
  have hvalid : ProtocolCliqueValid π := fun A B h => (hπ A B h).1
  -- Ramsey graph
  obtain ⟨G, hG, hGc⟩ := Counting.exists_ramsey_graph n hn2
  -- fiber with small cores
  obtain ⟨A, hA⟩ := Counting.core_sum_le BS π G s hπbits
  have hℓpos : 0 < ℓ := by
    have hpos : 0 < c₀ * (n : ℝ) ^ 2 / b ^ 2 := by
      have : (0:ℝ) < n := by linarith
      positivity
    have : (0 : ℝ) < ℓ := lt_of_lt_of_le hpos hℓlow
    exact_mod_cast this
  haveI : NeZero ℓ := ⟨by omega⟩
  set m := π.send (aliceGraph G A) with hm
  obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ
    (fun j => (commonCore BS π G m j).card) Finset.univ_nonempty
  have hℓmin : ℓ * (commonCore BS π G m i).card ≤ s := by
    have : ∑ _j : Fin ℓ, (commonCore BS π G m i).card ≤
        ∑ j, (commonCore BS π G m j).card :=
      Finset.sum_le_sum fun j _ => hi j (Finset.mem_univ j)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
    exact le_trans this hA
  -- Bob's input built from the true subset
  set bob := bobGraph BS π G m i (A i).val with hbob
  have hdisj : EdgeDisjoint (aliceGraph G A) bob :=
    edgeDisjoint_of_le (aliceGraph_le G A) (inducedEdges_le _ _)
  have happrox := hπ (aliceGraph G A) bob hdisj
  have h316 := lemma_3_16 BS hk9 π G A i
  have hmem : (A i).val ∈ projectedFiber BS π G m i := by
    unfold projectedFiber fiber
    exact Finset.mem_image.2 ⟨A, by simp [hm], rfl⟩
  have hout := Counting.output_card_le BS π hvalid G (3 * L) hG hGc A i (A i).val hmem
  -- combine
  have hω : ((aliceGraph G A ⊔ bob).cliqueNum : ℝ) ≤ β * (6 * L) := by
    have h1 := happrox.2
    rw [div_le_iff₀ (by linarith)] at h1
    have h2 : ((π.receive m bob).card : ℝ) ≤ 6 * L := by
      have := hout; rw [← hm, ← hbob] at this; linarith
    nlinarith
  have hcore : (k : ℝ) - 6 * x ≤ ((commonCore BS π G m i).card : ℝ) := by
    have : (k : ℝ) - ((commonCore BS π G m i).card : ℝ) ≤ β * (6 * L) := by
      have := h316; rw [← hm, ← hbob] at this; linarith
    rw [hx]; linarith
  have hsR : (ℓ : ℝ) * ((commonCore BS π G m i).card : ℝ) ≤ (s : ℝ) := by
    exact_mod_cast hℓmin
  have := final_arith c₀ ((n : ℝ) ^ 2) ℓ x b k _ s hc₀ (by positivity) hx1 hb1 hbx hkge
    hℓlow hcore hsR
  rw [hx] at this
  rw [mul_div_assoc] at this ⊢
  exact this
