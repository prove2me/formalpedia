-- Prove2me | solution 1 for Chemla2026.cont_attainment
-- status  : ACCEPTED   (prove)
-- author  : @solvestairs
-- created : 2026-12-14T17:45:53.669612+00:00
-- url     : https://prove2.me/submissions/090abeb0-e1a8-4f04-9136-7e65a39f80fc

import Theorems.hex_6f.hex_6a.Thm_Chemla2026_cont_upper_bound
import Theorems.hex_cc.hex_f1.Thm_Chemla2026_grid_frontier_bounds

open Chemla2026 MeasureTheory Filter Topology

noncomputable section

namespace BidEmbedding

abbrev Bids := Fin 2 → ℝ
abbrev Rule (M : ℝ) := {φ : ℝ → ℝ // Measurable φ ∧ ∀ x, φ x ∈ Set.Icc 0 M}
abbrev Grid (J : ℕ) := Profile (fun _ : Fin 2 => J)

variable {M ε η : ℝ} {J : ℕ}

lemma win_bounds (b : Bids) (i : Fin 2) :
    0 ≤ contWinProb b i ∧ contWinProb b i ≤ 1 := by
  unfold contWinProb
  split_ifs with h
  · have hc : 0 < (Finset.univ.filter fun j => b j = ⨆ k, b k).card :=
      Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
    exact ⟨by positivity, one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1)
      (by exact_mod_cast hc : (1 : ℝ) ≤ _) |>.trans (by norm_num)⟩
  · exact ⟨le_rfl, zero_le_one⟩

lemma swap_bdd (hM0 : 0 < M) {μ : Measure Bids} (hd : IsContDist (fun _ => M) μ)
    (i : Fin 2) :
    BddAbove (Set.range fun φ : Rule M =>
      ∫ b, (contPayoff (fun _ => M) (Function.update b i (φ.val (b i))) i -
        contPayoff (fun _ => M) b i) ∂μ) := by
  let : IsProbabilityMeasure μ := hd.1
  refine ⟨M, ?_⟩
  rintro _ ⟨φ, rfl⟩
  let f := fun b : Bids => contPayoff (fun _ => M) (Function.update b i (φ.val (b i))) i -
    contPayoff (fun _ => M) b i
  change (∫ b, f b ∂μ) ≤ M
  by_cases hf : Integrable f μ
  · have hm : f ≤ᵐ[μ] fun _ => M := by
      filter_upwards [hd.2] with b hb
      refine sub_le_self _ (mul_nonneg (sub_nonneg.mpr (hb i).2) (win_bounds b i).1) |>.trans ?_
      unfold contPayoff
      rw [Function.update_self]
      have hp := φ.property.2 (b i)
      exact (mul_le_of_le_one_right (sub_nonneg.mpr hp.2)
        (win_bounds _ i).2).trans (sub_le_self M hp.1)
    simpa using integral_mono_ae hf (integrable_const M) hm
  · rw [integral_undef hf]
    exact hM0.le

lemma floor_le_swap (hM0 : 0 < M) {μ : Measure Bids} (hd : IsContDist (fun _ => M) μ)
    (i : Fin 2) :
    contFloorGap (fun _ => M) μ i M ≤ contSwapGap (fun _ => M) μ i := by
  let : Nonempty (Set.Icc (0 : ℝ) M) := ⟨⟨0, le_rfl, hM0.le⟩⟩
  refine ciSup_le fun r => ?_
  let φ : Rule M := ⟨fun x => min M (max x r.val), by fun_prop,
    fun x => ⟨le_min hM0.le (le_max_of_le_right r.property.1), min_le_left _ _⟩⟩
  refine le_trans (le_of_eq ?_) (le_ciSup (swap_bdd hM0 hd i) φ)
  apply integral_congr_ae
  filter_upwards [hd.2] with b hb
  dsimp [φ]
  rw [min_eq_right (max_le (hb i).2 r.property.2)]

def feasible (M ε : ℝ) : Set ℝ :=
  {D | ∃ μ : Measure Bids, IsContDist (fun _ => M) μ ∧
    contSwapGap (fun _ => M) μ 0 ≤ ε ∧ contSwapGap (fun _ => M) μ 1 ≤ ε ∧ D = contShortfall μ M}

lemma upper (hM0 : 0 < M) : ∀ D ∈ feasible M ε, D ≤ hM M (2 * ε) := by
  rintro _ ⟨μ, hd, h0, h1, rfl⟩
  refine (cont_upper_bound (n := 0) (fun _ => M) (fun _ _ _ => le_rfl) hM0 μ hd).1.trans ?_
  unfold hM
  apply sub_le_sub_left
  apply (sq_le_sq₀ (le_max_right _ _) (le_max_right _ _)).2
  apply max_le_max _ le_rfl
  apply sub_le_sub_left
  exact Real.sqrt_le_sqrt (by
    rw [two_mul]
    exact add_le_add ((floor_le_swap hM0 hd 0).trans h0) ((floor_le_swap hM0 hd 1).trans h1))

lemma zero_mem (hM0 : 0 < M) (hε : 0 ≤ ε) : 0 ∈ feasible M ε := by
  let allM : Bids := fun _ => M
  have hw (i : Fin 2) : contSwapGap (fun _ => M) (Measure.dirac allM) i ≤ ε := by
    let : Nonempty (Rule M) := ⟨⟨fun _ => M, measurable_const, fun _ => ⟨hM0.le, le_rfl⟩⟩⟩
    refine ciSup_le fun φ => ?_
    rw [integral_dirac]
    let b := Function.update allM i (φ.val (allM i))
    have top : M ≤ ⨆ j, b j := by
      obtain ⟨j, hj⟩ := exists_ne i
      simpa only [b, Function.update_of_ne hj, allM] using le_ciSup (Finite.bddAbove_range b) j
    have hu : contPayoff (fun _ => M) b i = 0 := by
      unfold contPayoff contWinProb
      split_ifs with h
      · have : b i ≤ M := by simpa [b] using (φ.property.2 (allM i)).2
        rw [le_antisymm this (h.symm ▸ top : M ≤ b i), sub_self, zero_mul]
      · exact mul_zero _
    rw [hu]
    simpa [contPayoff, allM] using hε
  refine ⟨Measure.dirac allM, ⟨inferInstance, by
    rw [ae_dirac_eq]
    exact fun _ => ⟨hM0.le, le_rfl⟩⟩, hw 0, hw 1, ?_⟩
  simp [contShortfall, allM]

/- Raising a single bid can only improve its winning probability, including ties. -/
lemma win_mono (b : Bids) (i : Fin 2) {y : ℝ} (hy : b i ≤ y) :
    contWinProb b i ≤ contWinProb (Function.update b i y) i := by
  rcases hy.eq_or_lt with rfl | h
  · rw [Function.update_eq_self]
  by_cases hw : b i = ⨆ j, b j
  · let c := Function.update b i y
    have hi : c i = y := Function.update_self _ _ _
    have hl (j : Fin 2) (hj : j ≠ i) : c j < y := by
      have hb : b j ≤ b i := hw.symm ▸ le_ciSup (Finite.bddAbove_range b) j
      simpa only [c, Function.update_of_ne hj] using hb.trans_lt h
    have top : (⨆ j, c j) = y := by
      refine le_antisymm (ciSup_le fun j => ?_) (hi ▸ le_ciSup (Finite.bddAbove_range c) i)
      by_cases hj : j = i
      · exact le_of_eq (hj ▸ hi)
      · exact (hl j hj).le
    have only_i : (Finset.univ.filter fun j => c j = y) = {i} := by
      ext j
      by_cases hj : j = i
      · simp [hj, hi]
      · simp [hj, (hl j hj).ne]
    have hone : contWinProb c i = 1 := by
      unfold contWinProb
      rw [top, if_pos hi, only_i]
      simp
    exact (win_bounds b i).2.trans hone.ge
  · rw [show contWinProb b i = 0 by simp [contWinProb, hw]]
    exact (win_bounds _ i).1

def embed (η : ℝ) (b : Grid J) : Bids := fun i => (b i : ℝ) * η

def law (η : ℝ) (μ : Grid J → ℝ) : Measure Bids :=
  ∑ b, ENNReal.ofReal (μ b) • Measure.dirac (embed η b)

lemma law_dist (hη : 0 < η) {μ : Grid J → ℝ} (hd : IsDist μ) :
    IsContDist (fun _ => (J : ℝ) * η) (law η μ) := by
  constructor
  · constructor
    simp only [law, Measure.finsetSum_apply, Measure.smul_apply, Measure.dirac_apply_of_mem
      (Set.mem_univ _), smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun b _ => hd.1 b), hd.2, ENNReal.ofReal_one]
  · unfold law
    refine ae_finsetSum_measure_iff.mpr fun b _ => Measure.ae_smul_measure ?_ _
    rw [ae_dirac_eq]
    change ∀ i, embed η b i ∈ Set.Icc (0 : ℝ) ((J : ℝ) * η)
    intro i
    unfold embed
    exact ⟨by positivity, mul_le_mul_of_nonneg_right
      (by exact_mod_cast Nat.le_of_lt_succ (b i).isLt) hη.le⟩

lemma law_integral {μ : Grid J → ℝ} (hd : IsDist μ) (f : Bids → ℝ) :
    ∫ x, f x ∂law η μ = ∑ b, μ b * f (embed η b) := by
  unfold law
  rw [integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun b _ => ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hd.1 b), smul_eq_mul]
  · exact fun _ _ => (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

lemma top_embed (hη : 0 < η) (b : Grid J) :
    (⨆ i, embed η b i) = (topIdx b : ℝ) * η := by
  refine le_antisymm (ciSup_le fun i => ?_) ?_
  · have hi : (b i : ℕ) ≤ topIdx b :=
      Finset.le_sup (f := fun j => (b j : ℕ)) (Finset.mem_univ i)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hη.le
  · obtain ⟨i, _, hi⟩ := Finset.univ.exists_mem_eq_sup Finset.univ_nonempty
      (fun j => (b j : ℕ))
    unfold topIdx
    rw [hi]
    exact le_ciSup (Finite.bddAbove_range (embed η b)) i

lemma payoff_embed (hη : 0 < η) (b : Grid J) (i : Fin 2) :
    contPayoff (fun _ => (J : ℝ) * η) (embed η b) i = payoff η b i := by
  have he (j : Fin 2) : embed η b j = ↑(topIdx b) * η ↔ (b j : ℕ) = topIdx b := by
    simp [embed, mul_left_inj' hη.ne']
  have hp : contWinProb (embed η b) i = winProb b i := by
    unfold contWinProb winProb
    simp only [top_embed hη, he]
  unfold contPayoff payoff
  rw [hp, sub_mul _ _ η]
  rfl

lemma shortfall_embed (hη : 0 < η) {μ : Grid J → ℝ} (hd : IsDist μ) :
    contShortfall (law η μ) (J * η) = shortfall η μ J := by
  unfold contShortfall shortfall
  rw [law_integral hd]
  simp only [top_embed hη]

lemma round_up (hη : 0 < η) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (J * η)) :
    ∃ k : Fin (J + 1), x ≤ (k : ℝ) * η ∧ (k : ℝ) * η ≤ x + η := by
  have h := Nat.ceil_le.mpr ((div_le_iff₀ hη).mpr hx.2)
  refine ⟨⟨⌈x / η⌉₊, Nat.lt_succ_of_le h⟩, (div_le_iff₀ hη).mp (Nat.le_ceil _), ?_⟩
  have hr := mul_le_mul_of_nonneg_right
    (Nat.ceil_lt_add_one (div_nonneg hx.1 hη.le)).le hη.le
  rwa [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at hr

lemma round_payoff (hη : 0 < η) (b : Grid J) (i : Fin 2) {x : ℝ} (k : Fin (J + 1))
    (hl : x ≤ (k : ℝ) * η) (hu : (k : ℝ) * η ≤ x + η) :
    contPayoff (fun _ => (J : ℝ) * η) (Function.update (embed η b) i x) i ≤
      payoff η (Function.update b i k) i + η := by
  have he : embed η (Function.update b i k) = Function.update (embed η b) i ((k : ℝ) * η) := by
    funext j
    by_cases hj : j = i
    · simp [hj, embed]
    · simp [embed, Function.update_of_ne hj]
  let c := Function.update (embed η b) i x
  have hc : c i = x := Function.update_self _ _ _
  have hw := win_mono c i (hc.trans_le hl)
  simp only [c, Function.update_idem] at hw
  have hnn : 0 ≤ (J : ℝ) * η - (k : ℝ) * η :=
    sub_nonneg.mpr (mul_le_mul_of_nonneg_right
      (by exact_mod_cast Nat.le_of_lt_succ k.isLt) hη.le)
  rw [← payoff_embed hη, he]
  unfold contPayoff
  rw [Function.update_self, Function.update_self]
  have hw' := mul_le_mul_of_nonneg_left hw hnn
  have hp := win_bounds c i
  have hd := mul_le_mul_of_nonneg_right (show (k : ℝ) * η - x ≤ η by linarith) hp.1
  have he' := mul_le_of_le_one_right hη.le hp.2
  dsimp [c] at hd he' ⊢
  linarith

lemma swap_embed (hη : 0 < η) {μ : Grid J → ℝ} (hd : IsDist μ) (i : Fin 2) :
    contSwapGap (fun _ => (J : ℝ) * η) (law η μ) i ≤ swapGap η μ i + η := by
  let : Nonempty (Rule (J * η)) :=
    ⟨⟨fun _ => 0, measurable_const, fun _ => ⟨le_rfl, by positivity⟩⟩⟩
  refine ciSup_le fun φ => ?_
  choose ψ hl hu using fun k : Fin (J + 1) =>
    round_up (J := J) hη (φ.property.2 ((k : ℝ) * η))
  rw [law_integral hd]
  refine le_trans ?_ (add_le_add_left (le_ciSup
    (Finite.bddAbove_range (swapGain η μ i)) ψ) η)
  have he : (∑ b, μ b * η) = η := by rw [← Finset.sum_mul, hd.2, one_mul]
  conv_rhs => rhs; rw [← he]
  unfold swapGain
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [← mul_add, payoff_embed hη]
  refine mul_le_mul_of_nonneg_left ?_ (hd.1 b)
  rw [sub_add_eq_add_sub]
  exact sub_le_sub_right (round_payoff hη b i _ (hl (b i)) (hu (b i))) _

lemma lower_grid (hJ : 2 ≤ J) (hη : 0 < η) (hεη : η ≤ ε) :
    hM (J * η) (2 * (ε - η)) - 2 * η ≤ contFrontier (J * η) ε := by
  obtain ⟨hl, _, μ, hd, h0, h1, hf⟩ :=
    grid_frontier_bounds J hJ η hη (ε - η) (sub_nonneg.mpr hεη)
  have hp : (0 : ℝ) < J * η := by
    have : 0 < J := by omega
    positivity
  refine (le_max_right _ _).trans (hl.trans ?_)
  refine le_csSup (s := feasible (J * η) ε) ⟨hM (J * η) (2 * ε), fun D hD => upper hp D hD⟩
    ⟨law η μ, law_dist hη hd, (swap_embed hη hd 0).trans (by linarith),
      (swap_embed hη hd 1).trans (by linarith), ?_⟩
  rw [shortfall_embed hη hd, hf]

lemma lower (hM0 : 0 < M) (hε : 0 ≤ ε) : hM M (2 * ε) ≤ contFrontier M ε := by
  rcases hε.eq_or_lt with h | h
  · have hzero : hM M (2 * ε) = 0 := by
      simp [← h, hM, Real.sqrt_nonneg, Real.sq_sqrt hM0.le]
    rw [hzero]
    exact le_csSup (s := feasible M ε)
      ⟨hM M (2 * ε), fun D hD => upper hM0 D hD⟩ (zero_mem hM0 hε)
  let g (t : ℝ) := hM M (2 * (ε - t)) - 2 * t
  have hc : Continuous g := by unfold g hM; fun_prop
  have ht : Tendsto (fun J : ℕ => M / J) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun J : ℕ => g (M / J)) atTop (𝓝 (hM M (2 * ε))) := by
    simpa [Function.comp_def, g] using (hc.tendsto 0).comp ht
  apply le_of_tendsto hlim
  filter_upwards [eventually_ge_atTop 2, ht.eventually_le_const h] with J hJ hlt
  have hj : (0 : ℝ) < J := by exact_mod_cast (show 0 < J by omega)
  have hb := lower_grid hJ (div_pos hM0 hj) hlt
  rwa [mul_div_cancel₀ _ hj.ne'] at hb

end BidEmbedding

open BidEmbedding

theorem solution (M : ℝ) (hM0 : 0 < M) (ε : ℝ) (hε : 0 ≤ ε) :
    contFrontier M ε = hM M (2 * ε) ∧
    (ε ≤ M / 2 → Real.sqrt (M * (2 * ε)) ≤ contFrontier M ε ∧
      contFrontier M ε ≤ 2 * Real.sqrt (M * (2 * ε))) := by
  have he : contFrontier M ε = hM M (2 * ε) := le_antisymm
    (csSup_le (s := feasible M ε) ⟨0, zero_mem hM0 hε⟩ (upper hM0)) (lower hM0 hε)
  refine ⟨he, fun h => ?_⟩
  have hl := Real.sqrt_le_sqrt (show 2 * ε ≤ M by linarith)
  have hp : 0 ≤ 2 * ε := by positivity
  have hs := mul_le_mul_of_nonneg_right hl (Real.sqrt_nonneg (2 * ε))
  rw [he, Real.sqrt_mul hM0.le]
  unfold hM
  rw [max_eq_left (sub_nonneg.mpr hl)]
  constructor <;> nlinarith [Real.sq_sqrt hM0.le, Real.sq_sqrt hp]

end
