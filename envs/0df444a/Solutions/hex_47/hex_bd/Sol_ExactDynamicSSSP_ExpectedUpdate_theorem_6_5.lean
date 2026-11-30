-- Prove2me | solution 1 for ExactDynamicSSSP.ExpectedUpdate.theorem_6_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:09:00.138562+00:00
-- url     : https://prove2.me/submissions/1a4fddcf-afd3-4239-8bbf-8305e60cf1cb

import Mathlib
import Theorems.hex_18.hex_f6.Thm_ExactDynamicSSSP_ExpectedUpdate_lemma_6_3
import Theorems.hex_05.hex_ff.Thm_ExactDynamicSSSP_ExpectedUpdate_lemma_6_2
import Theorems.hex_90.hex_18.Thm_ExactDynamicSSSP_ExpectedUpdate_spt_isSPT
import Theorems.hex_45.hex_08.Thm_ExactDynamicSSSP_ExpectedUpdate_hopMax_dense

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace ExactDynamicSSSP.ExpectedUpdate.Glue65

open ExactDynamicSSSP.ExpectedUpdate

variable {n : ℕ}

instance instFinUnif65 (c : ℝ) : IsFiniteMeasure (unifIco c) := by
  unfold unifIco; infer_instance

theorem one_le_log {n : ℕ} (hn : 3 ≤ n) : 1 ≤ Real.log n := by
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have : Real.exp 1 ≤ n := le_trans (le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))) h3
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log n := Real.log_le_log (Real.exp_pos 1) this

theorem sample_adj (g : Sample n) (x y : Fin n) : g.graph.Adj x y ↔ ((x, y) ∈ g.1 ∧ x ≠ y) := by
  unfold WDigraph.Adj Sample.graph
  dsimp only
  split_ifs with h <;> simp [h] <;> rfl

theorem numArcs_of_mem {j : ℕ} (g : Sample n) (hg : g.1 ∈ arcSetsOfSize n j) :
    g.graph.numArcs = j := by
  obtain ⟨hsub, hcard⟩ := hg
  unfold WDigraph.numArcs WDigraph.arcs
  rw [← hcard]
  congr 1
  ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, sample_adj]
  constructor
  · exact fun h => h.1
  · intro h
    refine ⟨h, ?_⟩
    have := hsub h
    simp only [offDiagPairs, Finset.mem_offDiag] at this
    exact this.2.2

theorem ae_mem (C : ℝ) (j : ℕ) : ∀ᵐ g ∂(gnm n C j), g.1 ∈ arcSetsOfSize n j := by
  rw [ae_iff]
  have hfin : (arcSetsOfSize n j).Finite := Set.toFinite _
  have : {g : Sample n | ¬ g.1 ∈ arcSetsOfSize n j} = (arcSetsOfSize n j)ᶜ ×ˢ Set.univ := by
    ext g; simp
  rw [this, gnm, Measure.prod_prod]
  have h0 : uniformOn (arcSetsOfSize n j) (arcSetsOfSize n j)ᶜ = 0 :=
    (uniformOn_eq_zero_iff hfin).2 (Set.inter_compl_self _)
  rw [h0, zero_mul]

theorem sum_outDeg (G : WDigraph n) : ∑ x, (G.outDeg x : ℝ≥0∞) = G.numArcs := by
  have : ∑ x, G.outDeg x = G.numArcs := by
    unfold WDigraph.outDeg WDigraph.numArcs WDigraph.arcs
    simp only [Finset.card_filter]
    rw [Fintype.sum_prod_type]
  exact_mod_cast this

theorem sum_inDeg (G : WDigraph n) : ∑ x, (G.inDeg x : ℝ≥0∞) = G.numArcs := by
  have : ∑ x, G.inDeg x = G.numArcs := by
    unfold WDigraph.inDeg WDigraph.numArcs WDigraph.arcs
    simp only [Finset.card_filter]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
  exact_mod_cast this

theorem hop_le_max (s : Fin n) (g : Sample n) (x : Fin n) :
    (treeDepth (spt g.graph s) s x : ℝ≥0∞) ≤ hopMax s g := by
  have : hop s g x ≤ hopMax s g := Finset.le_sup (f := hop s g) (Finset.mem_univ x)
  exact_mod_cast this

/-- Pointwise: `𝔼_e q(e) ≤ (n / j) H_*`. -/
theorem q_pt (s : Fin n) {j : ℕ} (hj : 1 ≤ j) (g : Sample n) (hg : g.1 ∈ arcSetsOfSize n j) :
    arcAverage g.graph (subtreeSize s (spt g.graph s)) ≤
      ((j : ℝ≥0∞)⁻¹ * n) * (hopMax s g : ℝ≥0∞) := by
  have hm := numArcs_of_mem g hg
  have h := (lemma_6_2 g.graph s (spt g.graph s) (spt_isSPT g.graph s).1 (by rw [hm]; exact hj)).1
  rw [h, hm, mul_assoc]
  gcongr
  calc ∑ x, (treeDepth (spt g.graph s) s x : ℝ≥0∞) ≤ ∑ _x : Fin n, (hopMax s g : ℝ≥0∞) :=
        Finset.sum_le_sum fun x _ => hop_le_max s g x
    _ = n * hopMax s g := by simp

/-- Pointwise: `𝔼_e (f⁺(e) + f⁻(e)) ≤ 2 H_*`. -/
theorem f_pt (s : Fin n) {j : ℕ} (hj : 1 ≤ j) (g : Sample n) (hg : g.1 ∈ arcSetsOfSize n j) :
    arcAverage g.graph (fun e => subtreeOut g.graph s (spt g.graph s) e +
      subtreeIn g.graph s (spt g.graph s) e) ≤ 2 * (hopMax s g : ℝ≥0∞) := by
  have hm := numArcs_of_mem g hg
  have hT := (spt_isSPT g.graph s).1
  have h := lemma_6_2 g.graph s (spt g.graph s) hT (by rw [hm]; exact hj)
  have hsplit : arcAverage g.graph (fun e => subtreeOut g.graph s (spt g.graph s) e +
      subtreeIn g.graph s (spt g.graph s) e) =
      arcAverage g.graph (subtreeOut g.graph s (spt g.graph s)) +
        arcAverage g.graph (subtreeIn g.graph s (spt g.graph s)) := by
    unfold arcAverage
    rw [← mul_add, ← Finset.sum_add_distrib]
    push_cast; rfl
  rw [hsplit, h.2.1, h.2.2, ← mul_add, ← Finset.sum_add_distrib]
  have hj0 : (g.graph.numArcs : ℝ≥0∞) ≠ 0 := by rw [hm]; exact_mod_cast (by omega : j ≠ 0)
  have hjt : (g.graph.numArcs : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  calc (g.graph.numArcs : ℝ≥0∞)⁻¹ * ∑ x, ((g.graph.outDeg x : ℝ≥0∞) *
          (treeDepth (spt g.graph s) s x : ℝ≥0∞) +
        (g.graph.inDeg x : ℝ≥0∞) * (treeDepth (spt g.graph s) s x : ℝ≥0∞))
      ≤ (g.graph.numArcs : ℝ≥0∞)⁻¹ * ∑ x, ((g.graph.outDeg x : ℝ≥0∞) * hopMax s g +
          (g.graph.inDeg x : ℝ≥0∞) * hopMax s g) := by
        gcongr with x hx
        · exact_mod_cast hop_le_max s g x
        · exact_mod_cast hop_le_max s g x
    _ = (g.graph.numArcs : ℝ≥0∞)⁻¹ * ((g.graph.numArcs + g.graph.numArcs) * hopMax s g) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, sum_outDeg, sum_inDeg,
          add_mul]
    _ = 2 * (hopMax s g : ℝ≥0∞) := by
        rw [← two_mul]
        rw [show (g.graph.numArcs : ℝ≥0∞)⁻¹ * (2 * (g.graph.numArcs : ℝ≥0∞) * hopMax s g) =
            2 * hopMax s g * ((g.graph.numArcs : ℝ≥0∞)⁻¹ * g.graph.numArcs) by ring,
          ENNReal.inv_mul_cancel hj0 hjt, mul_one]

end ExactDynamicSSSP.ExpectedUpdate.Glue65

open ExactDynamicSSSP.ExpectedUpdate ExactDynamicSSSP.ExpectedUpdate.Glue65 in
theorem solution (C : ℝ) (hC : 0 < C) :
    ∃ K : ℝ, 0 < K ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 3 ≤ n → ∀ s : Fin n,
      (∀ j : ℕ, 512 * n * Real.log n ≤ j → j ≤ numPairs n →
        ∫⁻ g, arcAverage g.graph (subtreeSize s (spt g.graph s)) ∂(gnm n C j) ≤
            ENNReal.ofReal (K * n * Real.log n ^ 2 / j) ∧
        ∫⁻ g, arcAverage g.graph
            (fun e => subtreeOut g.graph s (spt g.graph s) e + subtreeIn g.graph s (spt g.graph s) e)
            ∂(gnm n C j) ≤ ENNReal.ofReal (K * Real.log n ^ 2)) ∧
      (∀ (m₀ : ℕ) (ops : ℕ → UpdKind) (t : ℕ), ValidOps n m₀ ops (t + 1) →
        512 * n * Real.log n ≤ (edgeCount m₀ ops t : ℝ) →
          expectedWork n C s m₀ ops t ≤ ENNReal.ofReal (K * Real.log n ^ 2)) := by
  obtain ⟨K3, hK3, n3, h3⟩ := lemma_6_3 C hC
  obtain ⟨Kd, hKd, nd, hd⟩ := hopMax_dense C hC
  refine ⟨2 * Kd + K3 * (1 + 2 * Kd), by positivity, max n3 nd, ?_⟩
  intro n hn hn3 s
  have hn3' : n3 ≤ n := le_trans (le_max_left _ _) hn
  have hnd : nd ≤ n := le_trans (le_max_right _ _) hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hL1 := one_le_log hn3
  have hL0 : 0 ≤ Real.log n := by linarith
  have hL2 : 1 ≤ Real.log n ^ 2 := by nlinarith
  have hKK : Kd ≤ 2 * Kd + K3 * (1 + 2 * Kd) := by
    have : 0 ≤ K3 * (1 + 2 * Kd) := by positivity
    linarith
  have hnL : (1 : ℝ) ≤ 512 * n * Real.log n := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    nlinarith
  refine ⟨fun j hj hjN => ?_, fun m₀ ops t hv hm => ?_⟩
  · have hjR : (1 : ℝ) ≤ j := le_trans hnL hj
    have hj1 : 1 ≤ j := by exact_mod_cast hjR
    have hjpos : (0 : ℝ) < j := by linarith
    have hD := hd n hnd s j hj hjN
    constructor
    · calc ∫⁻ g, arcAverage g.graph (subtreeSize s (spt g.graph s)) ∂(gnm n C j)
          ≤ ∫⁻ g, ((j : ℝ≥0∞)⁻¹ * n) * (hopMax s g : ℝ≥0∞) ∂(gnm n C j) :=
            lintegral_mono_ae ((ae_mem C j).mono fun g hg => q_pt s hj1 g hg)
        _ = ((j : ℝ≥0∞)⁻¹ * n) * ∫⁻ g, (hopMax s g : ℝ≥0∞) ∂(gnm n C j) := by
            rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2
              (by exact_mod_cast (by omega : j ≠ 0))) (ENNReal.natCast_ne_top _))]
        _ ≤ ((j : ℝ≥0∞)⁻¹ * n) * ENNReal.ofReal (Kd * Real.log n ^ 2) := by gcongr
        _ = ENNReal.ofReal (Kd * n * Real.log n ^ 2 / j) := by
            rw [← ENNReal.ofReal_natCast j, ← ENNReal.ofReal_inv_of_pos hjpos,
              ← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (by positivity)]
            congr 1; field_simp
        _ ≤ ENNReal.ofReal ((2 * Kd + K3 * (1 + 2 * Kd)) * n * Real.log n ^ 2 / j) := by
            apply ENNReal.ofReal_le_ofReal
            apply div_le_div_of_nonneg_right _ hjpos.le
            have : 0 ≤ n * Real.log n ^ 2 := by positivity
            nlinarith
    · calc ∫⁻ g, arcAverage g.graph (fun e => subtreeOut g.graph s (spt g.graph s) e +
              subtreeIn g.graph s (spt g.graph s) e) ∂(gnm n C j)
          ≤ ∫⁻ g, 2 * (hopMax s g : ℝ≥0∞) ∂(gnm n C j) :=
            lintegral_mono_ae ((ae_mem C j).mono fun g hg => f_pt s hj1 g hg)
        _ = 2 * ∫⁻ g, (hopMax s g : ℝ≥0∞) ∂(gnm n C j) := by
            rw [lintegral_const_mul' _ _ (by norm_num)]
        _ ≤ 2 * ENNReal.ofReal (Kd * Real.log n ^ 2) := by gcongr
        _ = ENNReal.ofReal (2 * Kd * Real.log n ^ 2) := by
            rw [mul_assoc, ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2 by norm_num), ENNReal.ofReal_ofNat]
        _ ≤ ENNReal.ofReal ((2 * Kd + K3 * (1 + 2 * Kd)) * Real.log n ^ 2) := by
            apply ENNReal.ofReal_le_ofReal
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            have : 0 ≤ K3 * (1 + 2 * Kd) := by positivity
            linarith
  · have h3' := h3 n hn3' hn3 s m₀ ops t hv
    generalize hmm : edgeCount m₀ ops t = m at h3' hm
    have hmR : (1 : ℝ) ≤ m := le_trans hnL hm
    have hm1 : 1 ≤ m := by exact_mod_cast hmR
    have hmpos : (0 : ℝ) < m := by linarith
    have hsup : (Jset n m).sup (fun j => ∫⁻ g, (hopMax s g : ℝ≥0∞) ∂(gnm n C j)) ≤
        ENNReal.ofReal (Kd * Real.log n ^ 2) := by
      refine Finset.sup_le fun j hj => ?_
      simp only [Jset, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hj
      obtain ⟨hjm, h1, h2⟩ := hj
      have : (m : ℝ) ≤ j := by
        rcases hjm with rfl | rfl
        · exact le_rfl
        · push_cast; linarith
      exact hd n hnd s j (le_trans hm this) h2
    have hfrac : 1 + n * Real.log n / m ≤ 2 := by
      have : n * Real.log n / m ≤ 1 := by
        rw [div_le_one hmpos]; nlinarith
      linarith
    refine (h3'.2 hm1).trans ?_
    calc ENNReal.ofReal K3 * (1 + ENNReal.ofReal (1 + n * Real.log n / m) *
          (Jset n m).sup (fun j => ∫⁻ g, (hopMax s g : ℝ≥0∞) ∂(gnm n C j)))
        ≤ ENNReal.ofReal K3 * (ENNReal.ofReal 1 + ENNReal.ofReal 2 *
            ENNReal.ofReal (Kd * Real.log n ^ 2)) := by
          rw [ENNReal.ofReal_one]; gcongr
      _ = ENNReal.ofReal (K3 * (1 + 2 * (Kd * Real.log n ^ 2))) := by
          rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by positivity),
            ← ENNReal.ofReal_mul hK3.le]
      _ ≤ ENNReal.ofReal ((2 * Kd + K3 * (1 + 2 * Kd)) * Real.log n ^ 2) := by
          apply ENNReal.ofReal_le_ofReal
          have e : (2 * Kd + K3 * (1 + 2 * Kd)) * Real.log n ^ 2 =
              2 * Kd * Real.log n ^ 2 + K3 * (Real.log n ^ 2 + 2 * (Kd * Real.log n ^ 2)) := by ring
          rw [e]
          have : K3 * (1 + 2 * (Kd * Real.log n ^ 2)) ≤
              K3 * (Real.log n ^ 2 + 2 * (Kd * Real.log n ^ 2)) :=
            mul_le_mul_of_nonneg_left (by linarith) hK3.le
          have : 0 ≤ 2 * Kd * Real.log n ^ 2 := by positivity
          linarith
