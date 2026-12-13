-- Prove2me | solution 1 for TaoBR.nikodymSetConjecture
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T14:17:58.266071+00:00
-- url     : https://prove2.me/submissions/8b7cd461-3c2e-4910-90b3-f2887a3853f0

import Mathlib
import Definitions.hex_2c.hex_4a.Def_TaoBR
import Theorems.hex_04.hex_e0.Thm_OAI_Analysis_Fourier_LocalSmoothing_Comparator_kakeya
import Theorems.hex_5d.hex_52.Thm_TaoBR_nikodymSetConjecture_of_kakeyaSetConjecture

set_option autoImplicit false
set_option autoImplicit false

open MeasureTheory Metric Filter Topology Set

theorem mk_pack_card {n : ℕ} (hn : 0 < n) {R δ : ℝ} (hR0 : 0 ≤ R) (hδ : 0 < δ)
    (t : Finset (EuclideanSpace ℝ (Fin n))) (ht : ∀ x ∈ t, ‖x‖ ≤ R)
    (hsep : ∀ x ∈ t, ∀ y ∈ t, x ≠ y → δ < dist x y) :
    (t.card : ℝ) * (δ / 2) ^ n ≤ (R + δ / 2) ^ n := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := inferInstance
  have hfr : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  have hd2 : 0 < δ / 2 := by positivity
  have hdisj : (↑t : Set (EuclideanSpace ℝ (Fin n))).PairwiseDisjoint
      (fun x => ball x (δ / 2)) := by
    intro x hx y hy hxy
    exact ball_disjoint_ball (by linarith [hsep x hx y hy hxy])
  have hsub : (⋃ x ∈ t, ball x (δ / 2)) ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) (R + δ / 2) := by
    intro z hz
    simp only [mem_iUnion, mem_ball] at hz
    obtain ⟨x, hx, hzx⟩ := hz
    rw [mem_ball, dist_zero_right]
    have := norm_le_norm_add_norm_sub' z x
    have h2 : ‖z - x‖ = dist z x := (dist_eq_norm z x).symm
    linarith [ht x hx]
  have hR : 0 < R + δ / 2 := by linarith
  set V := volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) with hV
  have hV0 : V ≠ 0 := (measure_ball_pos volume _ one_pos).ne'
  have hVt : V ≠ ⊤ := measure_ball_lt_top.ne
  have hvol := measure_mono (μ := volume) hsub
  rw [measure_biUnion_finset hdisj (fun b _ => measurableSet_ball)] at hvol
  simp only [Measure.addHaar_ball_of_pos volume _ hd2, Measure.addHaar_ball_of_pos volume _ hR,
    hfr, Finset.sum_const, nsmul_eq_mul] at hvol
  rw [← mul_assoc, ← hV] at hvol
  have h3 := (ENNReal.mul_le_mul_iff_left hV0 hVt).1 hvol
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
  exact h3

theorem mk_sep_finset_bound {n : ℕ} (hn : 0 < n) {S : Set (EuclideanSpace ℝ (Fin n))} {R δ : ℝ}
    (hR0 : 0 ≤ R) (hδ : 0 < δ) (hS : ∀ x ∈ S, ‖x‖ ≤ R) (C : Set (EuclideanSpace ℝ (Fin n)))
    (hCS : C ⊆ S) (hsep : C.Pairwise (fun x y => δ < dist x y)) (t : Finset (EuclideanSpace ℝ (Fin n)))
    (ht : ↑t ⊆ C) : (t.card : ℝ) ≤ (R + δ / 2) ^ n / (δ / 2) ^ n := by
  rw [le_div_iff₀ (by positivity)]
  exact mk_pack_card hn hR0 hδ t (fun x hx => hS x (hCS (ht hx)))
    (fun x hx y hy hxy => hsep (ht hx) (ht hy) hxy)

theorem mk_sep_finite {n : ℕ} (hn : 0 < n) {S : Set (EuclideanSpace ℝ (Fin n))} {R δ : ℝ}
    (hR0 : 0 ≤ R) (hδ : 0 < δ) (hS : ∀ x ∈ S, ‖x‖ ≤ R) (C : Set (EuclideanSpace ℝ (Fin n)))
    (hCS : C ⊆ S) (hsep : C.Pairwise (fun x y => δ < dist x y)) :
    C.Finite ∧ C.encard ≤ (⌊(R + δ / 2) ^ n / (δ / 2) ^ n⌋₊ : ℕ∞) := by
  have hfin : C.Finite := by
    by_contra hinf
    obtain ⟨t, ht, htc⟩ := Set.Infinite.exists_subset_card_eq hinf
      (⌊(R + δ / 2) ^ n / (δ / 2) ^ n⌋₊ + 1)
    have h1 := mk_sep_finset_bound hn hR0 hδ hS C hCS hsep t ht
    rw [htc] at h1
    have h2 := Nat.lt_floor_add_one ((R + δ / 2) ^ n / (δ / 2) ^ n)
    push_cast at h1
    linarith
  refine ⟨hfin, ?_⟩
  rw [hfin.encard_eq_coe_toFinset_card]
  have h1 := mk_sep_finset_bound hn hR0 hδ hS C hCS hsep hfin.toFinset (by simp)
  exact_mod_cast Nat.le_floor h1

theorem mk_cover {n : ℕ} (hn : 0 < n) {S : Set (EuclideanSpace ℝ (Fin n))} {R r : ℝ}
    (hR0 : 0 ≤ R) (hr : 0 < r) (hS : ∀ x ∈ S, ‖x‖ ≤ R) :
    ∃ m : ℕ, (m : ℝ) ≤ (R + r / 4) ^ n / (r / 4) ^ n ∧
      ∃ c : Fin m → EuclideanSpace ℝ (Fin n), S ⊆ ⋃ i, ball (c i) r := by
  have hr2 : 0 < r / 2 := by positivity
  set ε : NNReal := ⟨r / 2, hr2.le⟩ with hε
  have hεe : ((ε : NNReal) : ENNReal) = ENNReal.ofReal (r / 2) := by
    rw [hε, ENNReal.ofReal_eq_coe_nnreal hr2.le]
    rfl
  have hsepd : ∀ C : Set (EuclideanSpace ℝ (Fin n)), IsSeparated (ε : ENNReal) C →
      C.Pairwise (fun x y => r / 2 < dist x y) := by
    intro C hC x hx y hy hxy
    have h := hC hx hy hxy
    simp only [hεe, edist_dist] at h
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr2.le).1 h
  have h4 : r / 2 / 2 = r / 4 := by ring
  have hfinC := fun C hCS hC => mk_sep_finite hn hR0 hr2 hS C hCS (hsepd C hC)
  have hpack : Metric.packingNumber ε S ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ENat.natCast_ne_top ⌊(R + r / 2 / 2) ^ n / (r / 2 / 2) ^ n⌋₊) ?_
    unfold Metric.packingNumber
    exact iSup_le fun C => iSup_le fun hCS => iSup_le fun hC => (hfinC C hCS hC).2
  set M := Metric.maximalSeparatedSet ε S with hM
  have hMS : M ⊆ S := Metric.maximalSeparatedSet_subset
  have hMf := hfinC M hMS Metric.isSeparated_maximalSeparatedSet
  have hcov := Metric.isCover_maximalSeparatedSet hpack
  refine ⟨hMf.1.toFinset.card, ?_, fun i => (hMf.1.toFinset.equivFin.symm i : _), ?_⟩
  · have h1 := hMf.2
    rw [hMf.1.encard_eq_coe_toFinset_card] at h1
    have h2 : hMf.1.toFinset.card ≤ ⌊(R + r / 2 / 2) ^ n / (r / 2 / 2) ^ n⌋₊ := by
      exact_mod_cast h1
    rw [← h4]
    exact (Nat.cast_le.2 h2).trans (Nat.floor_le (by positivity))
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := hcov hx
    have hd : edist x y ≤ (ε : ENNReal) := hxy
    rw [hεe, edist_dist, ENNReal.ofReal_le_ofReal_iff hr2.le] at hd
    rw [mem_iUnion]
    refine ⟨hMf.1.toFinset.equivFin ⟨y, by simpa using hy⟩, ?_⟩
    simp only [Equiv.symm_apply_apply, mem_ball]
    linarith

theorem mk_N_spec {n : ℕ} (hn : 0 < n) {S : Set (EuclideanSpace ℝ (Fin n))} {R r : ℝ}
    (hR0 : 0 ≤ R) (hS : ∀ x ∈ S, ‖x‖ ≤ R) (hr : 0 < r) :
    ((sInf {m : ℕ | ∃ c : Fin m → EuclideanSpace ℝ (Fin n), S ⊆ ⋃ i, ball (c i) r} : ℕ) : ℝ) ≤
        (R + r / 4) ^ n / (r / 4) ^ n ∧
      ∃ c : Fin (sInf {m : ℕ | ∃ c : Fin m → EuclideanSpace ℝ (Fin n), S ⊆ ⋃ i, ball (c i) r}) →
        EuclideanSpace ℝ (Fin n), S ⊆ ⋃ i, ball (c i) r := by
  obtain ⟨m, hm, c, hc⟩ := mk_cover hn hR0 hr hS
  have hmem : m ∈ {m : ℕ | ∃ c : Fin m → EuclideanSpace ℝ (Fin n), S ⊆ ⋃ i, ball (c i) r} :=
    ⟨c, hc⟩
  exact ⟨(Nat.cast_le.2 (Nat.sInf_le hmem)).trans hm, Nat.sInf_mem ⟨m, hmem⟩⟩

theorem mk_log_inv_tendsto :
    Tendsto (fun r : ℝ => Real.log (1 / r)) (𝓝[>] (0 : ℝ)) atTop := by
  exact (Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero).congr
    (fun r => by rw [Function.comp_apply, one_div])

theorem mk_upper {n : ℕ} (hn : 0 < n) {S : Set (EuclideanSpace ℝ (Fin n))} {R : ℝ}
    (hR0 : 0 ≤ R) (hS : ∀ x ∈ S, ‖x‖ ≤ R) {t : ℝ} (ht : (n : ℝ) < t) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), Real.log
        ((sInf {m : ℕ | ∃ c : Fin m → EuclideanSpace ℝ (Fin n), S ⊆ ⋃ i, ball (c i) r} : ℕ) : ℝ) /
        Real.log (1 / r) < t := by
  set K : ℝ := n * Real.log (4 * R + 1) with hK
  have hK0 : 0 ≤ K := mul_nonneg (Nat.cast_nonneg n) (Real.log_nonneg (by linarith))
  have htn : 0 < t - n := by linarith
  have h1 := mk_log_inv_tendsto.eventually_gt_atTop (K / (t - n))
  have h2 : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
  filter_upwards [h1, h2] with r hL hr
  obtain ⟨hr0, hr1⟩ := hr
  have hLpos : 0 < Real.log (1 / r) := Real.log_pos (by rw [lt_div_iff₀ hr0]; linarith)
  have hKL : K < (t - n) * Real.log (1 / r) := by
    rw [div_lt_iff₀ htn] at hL; linarith
  set N := sInf {m : ℕ | ∃ c : Fin m → EuclideanSpace ℝ (Fin n), S ⊆ ⋃ i, ball (c i) r}
  have hN := (mk_N_spec hn hR0 hS hr0).1
  have hb : (R + r / 4) ^ n / (r / 4) ^ n ≤ ((4 * R + 1) / r) ^ n := by
    rw [← div_pow]
    apply pow_le_pow_left₀ (by positivity)
    rw [div_le_div_iff₀ (by positivity) hr0]
    nlinarith
  have hlogb : Real.log (((4 * R + 1) / r) ^ n) = K + n * Real.log (1 / r) := by
    rw [Real.log_pow, Real.log_div (by linarith) hr0.ne', one_div, Real.log_inv, hK]; ring
  have hlogN : Real.log (N : ℝ) ≤ K + n * Real.log (1 / r) := by
    rcases Nat.eq_zero_or_pos N with h0 | hpos
    · rw [h0, Nat.cast_zero, Real.log_zero]; positivity
    · rw [← hlogb]
      exact Real.log_le_log (by exact_mod_cast hpos) (hN.trans hb)
  rw [div_lt_iff₀ hLpos]
  nlinarith

theorem mk_sum_le {n : ℕ} (m : ℕ) (c : Fin m → EuclideanSpace ℝ (Fin n)) {r s : ℝ} (hr : 0 < r)
    (hs0 : 0 ≤ s) (hm : (m : ℝ) * (2 * r) ^ s ≤ 2 ^ s) :
    ∑ i, ediam (ball (c i) r) ^ s ≤ ENNReal.ofReal (2 ^ s) := by
  have hd : ∀ i, ediam (ball (c i) r) ^ s ≤ ENNReal.ofReal ((2 * r) ^ s) := by
    intro i
    rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) hs0]
    apply ENNReal.rpow_le_rpow _ hs0
    rw [← Metric.eball_ofReal]
    refine (Metric.ediam_eball_le).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  calc ∑ i, ediam (ball (c i) r) ^ s ≤ ∑ _i : Fin m, ENNReal.ofReal ((2 * r) ^ s) :=
        Finset.sum_le_sum fun i _ => hd i
    _ = ENNReal.ofReal ((m : ℝ) * (2 * r) ^ s) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ENNReal.ofReal_mul (Nat.cast_nonneg m), ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (2 ^ s) := ENNReal.ofReal_le_ofReal hm

theorem mk_count_le {N : ℕ} {r s : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (h : Real.log (N : ℝ) / Real.log (1 / r) ≤ s) : (N : ℝ) * (2 * r) ^ s ≤ 2 ^ s := by
  have hL : 0 < Real.log (1 / r) := Real.log_pos (by rw [lt_div_iff₀ hr]; linarith)
  have hNle : (N : ℝ) ≤ (1 / r) ^ s := by
    rcases Nat.eq_zero_or_pos N with h0 | hpos
    · rw [h0, Nat.cast_zero]; positivity
    · have hN : (0 : ℝ) < N := by exact_mod_cast hpos
      rw [div_le_iff₀ hL] at h
      rw [Real.rpow_def_of_pos (by positivity), ← Real.exp_log hN]
      exact Real.exp_le_exp.2 (by linarith)
  calc (N : ℝ) * (2 * r) ^ s ≤ (1 / r) ^ s * (2 * r) ^ s :=
        mul_le_mul_of_nonneg_right hNle (by positivity)
    _ = 2 ^ s := by
        rw [← Real.mul_rpow (by positivity) (by positivity)]
        congr 1
        field_simp

theorem mk_lower {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))} (N : ℝ → ℕ)
    (hcov : ∀ r : ℝ, 0 < r → ∃ c : Fin (N r) → EuclideanSpace ℝ (Fin n), S ⊆ ⋃ i, ball (c i) r)
    (hdim : dimH S = n) {s : ℝ} (hs : s < n) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), s < Real.log (N r : ℝ) / Real.log (1 / r) := by
  have h2 : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
  rcases lt_or_ge s 0 with hs0 | hs0
  · filter_upwards [h2] with r hr
    have hL : 0 < Real.log (1 / r) := Real.log_pos (by rw [lt_div_iff₀ hr.1]; linarith [hr.2])
    exact lt_of_lt_of_le hs0 (div_nonneg (Real.log_natCast_nonneg _) hL.le)
  by_contra hcon
  rw [Filter.not_eventually] at hcon
  have hfreq : ∃ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioo (0 : ℝ) 1 ∧
      Real.log (N r : ℝ) / Real.log (1 / r) ≤ s :=
    (hcon.and_eventually h2).mono fun r h => ⟨h.2, not_lt.1 h.1⟩
  have hne := Filter.frequently_iff_neBot.1 hfreq
  have hex : ∀ r : ℝ, ∃ c : Fin (N r) → EuclideanSpace ℝ (Fin n),
      0 < r → S ⊆ ⋃ i, ball (c i) r := fun r => by
    by_cases hr : 0 < r
    · obtain ⟨c, hc⟩ := hcov r hr
      exact ⟨c, fun _ => hc⟩
    · exact ⟨fun _ => 0, fun h => absurd h hr⟩
  choose c hc using hex
  set l := 𝓝[>] (0 : ℝ) ⊓ 𝓟 {r | r ∈ Ioo (0 : ℝ) 1 ∧
      Real.log (N r : ℝ) / Real.log (1 / r) ≤ s} with hl
  have hA : ∀ᶠ r in l, r ∈ Ioo (0 : ℝ) 1 ∧ Real.log (N r : ℝ) / Real.log (1 / r) ≤ s :=
    mem_inf_of_right (mem_principal_self _)
  have hl0 : l ≤ 𝓝 (0 : ℝ) := inf_le_left.trans nhdsWithin_le_nhds
  have htend : Tendsto (fun r : ℝ => ENNReal.ofReal (2 * r)) l (𝓝 0) := by
    have h := ENNReal.tendsto_ofReal ((tendsto_id.const_mul (2 : ℝ)).mono_left hl0)
    simpa using h
  have hμ := MeasureTheory.Measure.hausdorffMeasure_le_liminf_sum s S
    (fun r : ℝ => ENNReal.ofReal (2 * r)) htend (fun r i => ball (c r i) r)
    (hA.mono fun r hr i => by
      rw [← Metric.eball_ofReal]
      refine (Metric.ediam_eball_le).trans (le_of_eq ?_)
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat])
    (hA.mono fun r hr => hc r hr.1.1)
  have hlim : Filter.liminf (fun r : ℝ => ∑ i, ediam (ball (c r i) r) ^ s) l ≤
      ENNReal.ofReal (2 ^ s) :=
    liminf_le_of_frequently_le' (hA.mono fun r hr =>
      mk_sum_le (N r) (c r) hr.1.1 hs0 (mk_count_le hr.1.1 hr.1.2 hr.2)).frequently
  have hfin : MeasureTheory.Measure.hausdorffMeasure ((s.toNNReal : NNReal) : ℝ) S ≠ ⊤ := by
    rw [Real.coe_toNNReal s hs0]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hμ.trans hlim)
  have hle := dimH_le_of_hausdorffMeasure_ne_top hfin
  rw [hdim] at hle
  have : ((n : NNReal) : ENNReal) ≤ (s.toNNReal : ENNReal) := by simpa using hle
  have h3 := NNReal.coe_le_coe.2 (ENNReal.coe_le_coe.1 this)
  rw [Real.coe_toNNReal s hs0, NNReal.coe_natCast] at h3
  linarith

/-- An FCP Kakeya set (a segment `[a, a + v]` per unit `v`) is an OAI Kakeya set (a segment
`x + t v`, `t ∈ [-1/2, 1/2]`): take `x = a + v/2`. -/
theorem k1_isKakeya {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n))) (h : FCP.Kakeya.IsKakeya S) :
    OAI.Analysis.Fourier.LocalSmoothing.Comparator.Implications.IsKakeyaSet
      (n := n) S := by
  intro ω hω
  obtain ⟨a, ha⟩ := h ω hω
  refine ⟨a + (1 / 2 : ℝ) • ω, ?_⟩
  rintro y ⟨t, ht, rfl⟩
  apply ha
  refine ⟨t + 1 / 2, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
  simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_sub_cancel_left]
  module

theorem mk_tendsto {n : ℕ} (hn : 0 < n) {S : Set (EuclideanSpace ℝ (Fin n))}
    (hb : Bornology.IsBounded S) (hdim : dimH S = n) :
    Tendsto (fun r : ℝ => Real.log
        ((sInf {m : ℕ | ∃ c : Fin m → EuclideanSpace ℝ (Fin n), S ⊆ ⋃ i, ball (c i) r} : ℕ) : ℝ) /
        Real.log (1 / r)) (𝓝[>] (0 : ℝ)) (𝓝 (n : ℝ)) := by
  obtain ⟨R, hR⟩ := hb.subset_closedBall 0
  have hS : ∀ x ∈ S, ‖x‖ ≤ max R 0 := fun x hx => by
    have := hR hx
    rw [mem_closedBall, dist_zero_right] at this
    exact this.trans (le_max_left _ _)
  refine tendsto_order.2 ⟨fun s hs => ?_, fun t ht => mk_upper hn (le_max_right _ _) hS ht⟩
  exact mk_lower (fun r => sInf {m : ℕ | ∃ c : Fin m → EuclideanSpace ℝ (Fin n),
      S ⊆ ⋃ i, ball (c i) r}) (fun r hr => (mk_N_spec hn (le_max_right _ _) hS hr).2) hdim hs

theorem k8_kakeya (n : ℕ) (hn : 2 ≤ n) : TaoBR.KakeyaSetConjecture n := by
  intro K hb hK
  have hdim : dimH K = n :=
    OAI.Analysis.Fourier.LocalSmoothing.Comparator.kakeya n hn K (k1_isKakeya K hK)
  have h := mk_tendsto (by omega) hb hdim
  exact ⟨h.liminf_eq, h.limsup_eq⟩

theorem solution (n : ℕ) (hn : 2 ≤ n) : TaoBR.NikodymSetConjecture n :=
  TaoBR.nikodymSetConjecture_of_kakeyaSetConjecture n hn (k8_kakeya n hn)
