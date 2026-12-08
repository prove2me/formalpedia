-- Prove2me | solution 1 for ObsArrivalPricing.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-07T23:29:45.612525+00:00
-- url     : https://prove2.me/submissions/d27d740b-9f75-4691-b804-a68731f01769

import Mathlib
import Definitions.hex_02.hex_4d.Def_ObsArrivalPricing_PeriodicPolicy
import Theorems.hex_19.hex_59.Thm_ObsArrivalPricing_buyer_problem_solvable
import Theorems.hex_53.hex_9f.Thm_ObsArrivalPricing_phat_feasible
import Theorems.hex_f9.hex_dd.Thm_ObsArrivalPricing_lemma_3
import Theorems.hex_00.hex_3b.Thm_ObsArrivalPricing_optimal_c

open MeasureTheory Set Filter Topology ObsArrivalPricing
open scoped ENNReal

/-! ### Measurability of `rev` for an admissible price function -/

private lemma measurable_admissible_zero {vbar : ℝ} {q : ℝ → ℝ} (hq : IsAdmissible vbar q) :
    Measurable (fun t : ℝ => if 0 ≤ t then q t else 0) := by
  apply measurable_of_Ioi
  intro r
  have hopen_set : ∃ W : Set ℝ, IsOpen W ∧ W ∩ Ici 0 = {t : ℝ | 0 ≤ t ∧ r < q t} := by
    have hex : ∀ x : {t : ℝ // 0 ≤ t ∧ r < q t},
        ∃ U : Set ℝ, IsOpen U ∧ x.1 ∈ U ∧ ∀ y ∈ U ∩ Ici 0, r < q y := by
      intro x
      have hmem : {y : ℝ | r < q y} ∈ 𝓝[Ici 0] x.1 := hq.1 x.1 x.2.1 r x.2.2
      rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at hmem
      obtain ⟨V, hV, hsub⟩ := hmem
      rw [mem_nhds_iff] at hV
      obtain ⟨U, hUV, hUopen, hxU⟩ := hV
      exact ⟨U, hUopen, hxU, fun y hy => hsub ⟨hUV hy.1, hy.2⟩⟩
    choose U hUopen hxU hUsub using hex
    refine ⟨⋃ x, U x, isOpen_iUnion hUopen, ?_⟩
    ext y
    simp only [mem_inter_iff, mem_iUnion, mem_Ici, mem_ofPred_eq]
    constructor
    · rintro ⟨⟨x, hyUx⟩, hy0⟩
      exact ⟨hy0, hUsub x y ⟨hyUx, hy0⟩⟩
    · rintro ⟨hy0, hyr⟩
      exact ⟨⟨⟨y, hy0, hyr⟩, hxU ⟨y, hy0, hyr⟩⟩, hy0⟩
  obtain ⟨W, hWopen, hWeq⟩ := hopen_set
  have hmeas_pos : MeasurableSet {t : ℝ | 0 ≤ t ∧ r < q t} := by
    rw [← hWeq]
    exact hWopen.measurableSet.inter measurableSet_Ici
  have hpre : (fun t : ℝ => if 0 ≤ t then q t else 0) ⁻¹' Ioi r =
      {t : ℝ | 0 ≤ t ∧ r < q t} ∪ {t : ℝ | t < 0 ∧ r < 0} := by
    ext t
    simp only [mem_preimage, mem_Ioi, mem_union, mem_ofPred_eq]
    by_cases ht : 0 ≤ t
    · simp [ht, not_lt.mpr ht]
    · have hlt : t < 0 := lt_of_not_ge ht
      simp [ht, hlt]
  rw [hpre]
  apply hmeas_pos.union
  by_cases hr : r < 0
  · convert measurableSet_Iio (a := (0 : ℝ)) using 1
    ext t; simp [hr]
  · convert MeasurableSet.empty using 1
    ext t; simp [hr]

private lemma measurable_of_antitone_lipschitz (F : ℝ → ℝ → ℝ)
    (hanti : ∀ v, Antitone (fun a => F a v))
    (hlip : ∀ a v1 v2, |F a v1 - F a v2| ≤ |v1 - v2|) :
    Measurable (Function.uncurry F) := by
  let Fn : ℕ → ℝ × ℝ → ℝ := fun n p =>
    F p.1 ((⌊(2 : ℝ) ^ n * p.2⌋ : ℝ) / (2 : ℝ) ^ n)
  have hFn_meas : ∀ n : ℕ, Measurable (Fn n) := by
    intro n
    let g : ℝ × ℤ → ℝ := fun x => F x.1 ((x.2 : ℝ) / (2 : ℝ) ^ n)
    have hg_meas : Measurable g := by
      intro U hU
      have heq : g ⁻¹' U = ⋃ k : ℤ, ((fun a => F a ((k : ℝ) / (2 : ℝ) ^ n)) ⁻¹' U) ×ˢ {k} := by
        ext ⟨a, k⟩
        simp [g]
      rw [heq]
      exact MeasurableSet.iUnion fun k =>
        ((hanti ((k : ℝ) / (2 : ℝ) ^ n)).measurable hU).prod (measurableSet_singleton k)
    have hpair : Measurable (fun p : ℝ × ℝ => (p.1, ⌊(2 : ℝ) ^ n * p.2⌋)) :=
      measurable_fst.prodMk (Int.measurable_floor.comp (measurable_const.mul measurable_snd))
    exact hg_meas.comp hpair
  have htend : ∀ p : ℝ × ℝ, Tendsto (fun n => Fn n p) atTop (𝓝 (Function.uncurry F p)) := by
    intro p
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hpow : Tendsto (fun n : ℕ => ((1 / 2 : ℝ) ^ n)) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hpow) ε hε
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq]
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hfl1 : (⌊(2 : ℝ) ^ n * p.2⌋ : ℝ) ≤ (2 : ℝ) ^ n * p.2 := Int.floor_le _
    have hfl2 : (2 : ℝ) ^ n * p.2 - 1 < (⌊(2 : ℝ) ^ n * p.2⌋ : ℝ) := by
      linarith [Int.lt_floor_add_one ((2 : ℝ) ^ n * p.2)]
    have hdiff : |(⌊(2 : ℝ) ^ n * p.2⌋ : ℝ) / (2 : ℝ) ^ n - p.2| ≤ (1 / 2 : ℝ) ^ n := by
      rw [abs_le]
      have hdiv_eq : (1 / 2 : ℝ) ^ n = 1 / (2 : ℝ) ^ n := by rw [one_div_pow]
      rw [hdiv_eq]
      constructor
      · rw [le_sub_iff_add_le, le_div_iff₀ h2pos]
        have hmul : (-(1 / (2 : ℝ) ^ n) + p.2) * (2 : ℝ) ^ n = (2 : ℝ) ^ n * p.2 - 1 := by
          field_simp [h2pos.ne']
          ring
        linarith
      · rw [sub_le_iff_le_add]
        have h' : (⌊(2 : ℝ) ^ n * p.2⌋ : ℝ) / (2 : ℝ) ^ n ≤ p.2 :=
          (div_le_iff₀ h2pos).mpr (by linarith)
        have hnn : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ n := by positivity
        linarith
    have hN' := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hN'
    exact lt_of_le_of_lt (le_trans (hlip p.1 _ _) hdiff) hN'
  exact measurable_of_tendsto_metrizable hFn_meas (tendsto_pi_nhds.mpr htend)

private lemma upperSemicontinuousOn_U {μ vbar : ℝ} {q : ℝ → ℝ}
    (hq : IsAdmissible vbar q) (v : ℝ) :
    UpperSemicontinuousOn (U μ q v) (Ici 0) := by
  intro x hx y hy
  have hce : 0 < Real.exp (-μ * x) := Real.exp_pos (-μ * x)
  have hlt : v - q x < y / Real.exp (-μ * x) := by
    rw [lt_div_iff₀ hce]
    simpa [U, mul_comm] using hy
  let m : ℝ := (v - q x + y / Real.exp (-μ * x)) / 2
  have hm1 : v - m < q x := by dsimp only [m]; linarith
  have hm2 : Real.exp (-μ * x) * m < y := by
    have : m < y / Real.exp (-μ * x) := by dsimp only [m]; linarith
    have := (lt_div_iff₀ hce).mp this
    linarith
  have h1 : ∀ᶠ z in 𝓝[Ici 0] x, v - m < q z := hq.1 x hx (v - m) hm1
  have hcont : Continuous (fun z : ℝ => Real.exp (-μ * z) * m) := by fun_prop
  have h2 : ∀ᶠ z in 𝓝[Ici 0] x, Real.exp (-μ * z) * m < y :=
    nhdsWithin_le_nhds (hcont.continuousAt.eventually (Iio_mem_nhds hm2))
  filter_upwards [h1, h2] with z hz1 hz2
  have hz_lt : v - q z < m := by linarith
  have hmul : Real.exp (-μ * z) * (v - q z) < Real.exp (-μ * z) * m :=
    mul_lt_mul_of_pos_left hz_lt (Real.exp_pos _)
  exact lt_trans hmul hz2

private lemma bddAbove_U_on {μ vbar : ℝ} (hμ : 0 < μ) {q : ℝ → ℝ}
    (hq : IsAdmissible vbar q) {S : Set ℝ} (hS : S ⊆ Ici 0) (v : ℝ) :
    BddAbove (U μ q v '' S) := by
  refine ⟨max v 0, ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  have hs0 : 0 ≤ s := hS hs
  have hqs : 0 ≤ q s := (hq.2.1 s hs0).1
  have hexp_le : Real.exp (-μ * s) ≤ 1 := by
    rw [Real.exp_le_one_iff]; nlinarith
  have h1 : v - q s ≤ max v 0 := le_trans (by linarith) (le_max_left v 0)
  have h2 : Real.exp (-μ * s) * (v - q s) ≤ Real.exp (-μ * s) * max v 0 :=
    mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg _)
  have h3 : Real.exp (-μ * s) * max v 0 ≤ 1 * max v 0 :=
    mul_le_mul_of_nonneg_right hexp_le (le_max_right v 0)
  simpa [U] using le_trans h2 h3

private lemma exists_max_on_Icc_of_usc {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : UpperSemicontinuousOn f (Icc a b)) (hbdd : BddAbove (f '' Icc a b)) :
    ∃ x ∈ Icc a b, ∀ y ∈ Icc a b, f y ≤ f x := by
  have hne : (f '' Icc a b).Nonempty := ⟨f a, a, left_mem_Icc.mpr hab, rfl⟩
  set L : ℝ := sSup (f '' Icc a b)
  have hle : ∀ y ∈ Icc a b, f y ≤ L := fun y hy => le_csSup hbdd ⟨y, hy, rfl⟩
  have hex : ∀ n : ℕ, ∃ x ∈ Icc a b, L - 1 / ((n : ℝ) + 1) < f x := by
    intro n
    have hlt : L - 1 / ((n : ℝ) + 1) < L := by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    obtain ⟨_, ⟨x, hx, rfl⟩, hfx⟩ := exists_lt_of_lt_csSup hne hlt
    exact ⟨x, hx, hfx⟩
  choose seq hseq_mem hseq_gt using hex
  obtain ⟨x, hx_mem, φ, hφ_mono, hφ_tend⟩ := isCompact_Icc.tendsto_subseq hseq_mem
  refine ⟨x, hx_mem, fun y hy => le_trans (hle y hy) ?_⟩
  by_contra hlt
  push Not at hlt
  let m : ℝ := (f x + L) / 2
  have hm1 : f x < m := by dsimp only [m]; linarith
  have hm2 : m < L := by dsimp only [m]; linarith
  have husc : ∀ᶠ z in 𝓝[Icc a b] x, f z < m := hf x hx_mem m hm1
  have htend_within : Tendsto (seq ∘ φ) atTop (𝓝[Icc a b] x) :=
    tendsto_nhdsWithin_iff.mpr ⟨hφ_tend, Filter.Eventually.of_forall fun k => hseq_mem (φ k)⟩
  have hev1 : ∀ᶠ k in atTop, f (seq (φ k)) < m := htend_within.eventually husc
  have htend_inv : Tendsto (fun k : ℕ => L - 1 / ((φ k : ℝ) + 1)) atTop (𝓝 (L - 0)) := by
    have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    exact tendsto_const_nhds.sub (h1.comp hφ_mono.tendsto_atTop)
  rw [sub_zero] at htend_inv
  have hev2 : ∀ᶠ k in atTop, m < L - 1 / ((φ k : ℝ) + 1) :=
    htend_inv.eventually (Ioi_mem_nhds hm2)
  obtain ⟨k, hk1, hk2⟩ := (hev1.and hev2).exists
  have hgt := hseq_gt (φ k)
  linarith

private lemma sSup_U_lipschitz {μ vbar : ℝ} (hμ : 0 < μ) {q : ℝ → ℝ}
    (hq : IsAdmissible vbar q) {S : Set ℝ} (hS : S ⊆ Ici 0) (hne : S.Nonempty) (v1 v2 : ℝ) :
    |sSup (U μ q v1 '' S) - sSup (U μ q v2 '' S)| ≤ |v1 - v2| := by
  have hstep : ∀ u1 u2 : ℝ, sSup (U μ q u1 '' S) - sSup (U μ q u2 '' S) ≤ |u1 - u2| := by
    intro u1 u2
    rw [sub_le_iff_le_add']
    apply csSup_le (hne.image _)
    rintro _ ⟨s, hs, rfl⟩
    have hs0 : 0 ≤ s := hS hs
    have hexp_le : Real.exp (-μ * s) ≤ 1 := by
      rw [Real.exp_le_one_iff]; nlinarith
    have hdiff : U μ q u1 s - U μ q u2 s ≤ |u1 - u2| := by
      have hEq : U μ q u1 s - U μ q u2 s = Real.exp (-μ * s) * (u1 - u2) := by
        unfold U; ring
      rw [hEq]
      calc Real.exp (-μ * s) * (u1 - u2)
          ≤ Real.exp (-μ * s) * |u1 - u2| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) (Real.exp_nonneg _)
        _ ≤ 1 * |u1 - u2| := mul_le_mul_of_nonneg_right hexp_le (abs_nonneg _)
        _ = |u1 - u2| := one_mul _
    have hle2 : U μ q u2 s ≤ sSup (U μ q u2 '' S) :=
      le_csSup (bddAbove_U_on hμ hq hS u2) ⟨s, hs, rfl⟩
    linarith
  rw [abs_le]
  exact ⟨by have := hstep v2 v1; rw [abs_sub_comm] at this; linarith, hstep v1 v2⟩

private lemma exists_measurable_rev_eq {vbar δ μ : ℝ} (hμ : 0 < μ) {q : ℝ → ℝ}
    (hq : IsAdmissible vbar q) :
    ∃ Ψ : ℝ × ℝ → ℝ≥0∞, Measurable Ψ ∧
      ∀ a v, 0 ≤ a → Ψ (a, v) = ENNReal.ofReal (rev δ μ q a v) := by
  let M : ℝ → ℝ → ℝ := fun a v => sSup (U μ q v '' Ici (max a 0))
  let Mb : ℝ → ℝ → ℝ → ℝ := fun b a v => sSup (U μ q v '' Icc (max (min a b) 0) b)
  have hM_meas : Measurable (Function.uncurry M) := by
    apply measurable_of_antitone_lipschitz
    · intro v a1 a2 hle
      dsimp only [M]
      apply csSup_le_csSup (bddAbove_U_on hμ hq (fun _ hx => le_trans (le_max_right a1 0) hx) v)
        (nonempty_Ici.image _)
      apply image_mono
      exact Ici_subset_Ici.mpr (max_le_max_right 0 hle)
    · intro a v1 v2
      exact sSup_U_lipschitz hμ hq (fun _ hx => le_trans (le_max_right a 0) hx)
        nonempty_Ici v1 v2
  have hMb_meas : ∀ b : ℝ, 0 ≤ b → Measurable (Function.uncurry (Mb b)) := by
    intro b hb
    apply measurable_of_antitone_lipschitz
    · intro v a1 a2 hle
      dsimp only [Mb]
      have h1 : max (min a1 b) 0 ≤ max (min a2 b) 0 :=
        max_le_max_right 0 (min_le_min_right b hle)
      have h2 : max (min a2 b) 0 ≤ b := max_le (min_le_right _ _) hb
      apply csSup_le_csSup
        (bddAbove_U_on hμ hq (fun _ hx => le_trans (le_max_right (min a1 b) 0) hx.1) v)
        ((nonempty_Icc.mpr h2).image _)
      apply image_mono
      exact Icc_subset_Icc_left h1
    · intro a v1 v2
      have h2 : max (min a b) 0 ≤ b := max_le (min_le_right _ _) hb
      exact sSup_U_lipschitz hμ hq (fun _ hx => le_trans (le_max_right (min a b) 0) hx.1)
        (nonempty_Icc.mpr h2) v1 v2
  -- Purchase region P = { (a, v) | 0 ≤ a ∧ ∃ t, IsPurchase μ q a v t }
  let P : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 ≤ p.1 ∧ ∃ t, IsPurchase μ q p.1 p.2 t}
  have hP_eq : P = {p : ℝ × ℝ | 0 ≤ p.1} ∩
      ⋃ n : ℕ, {p : ℝ × ℝ | p.1 ≤ (n : ℝ) ∧ 0 ≤ Mb (n : ℝ) p.1 p.2} := by
    ext ⟨a, v⟩
    simp only [P, mem_ofPred_eq, mem_inter_iff, mem_iUnion]
    constructor
    · rintro ⟨ha, hex⟩
      refine ⟨ha, ?_⟩
      obtain ⟨s, hsa, hsU⟩ := (buyer_problem_solvable hμ hq ha v).1.mp hex
      obtain ⟨n, hn⟩ := exists_nat_ge s
      refine ⟨n, le_trans hsa hn, ?_⟩
      have hmin : max (min a (n : ℝ)) 0 = a := by
        rw [min_eq_left (le_trans hsa hn), max_eq_left ha]
      have hmem : s ∈ Icc (max (min a (n : ℝ)) 0) (n : ℝ) := by rw [hmin]; exact ⟨hsa, hn⟩
      exact le_trans hsU (le_csSup
        (bddAbove_U_on hμ hq (fun _ hx => le_trans (le_max_right (min a (n : ℝ)) 0) hx.1) v)
        ⟨s, hmem, rfl⟩)
    · rintro ⟨ha, n, han, hMb_nn⟩
      refine ⟨ha, (buyer_problem_solvable hμ hq ha v).1.mpr ?_⟩
      have hmin : max (min a (n : ℝ)) 0 = a := by
        rw [min_eq_left han, max_eq_left ha]
      have hIcc_sub : Icc a (n : ℝ) ⊆ Ici 0 := fun _ hx => le_trans ha hx.1
      obtain ⟨s0, hs0_mem, hs0_max⟩ := exists_max_on_Icc_of_usc han
        ((upperSemicontinuousOn_U hq v).mono hIcc_sub)
        (bddAbove_U_on hμ hq hIcc_sub v)
      have hMb_le : Mb (n : ℝ) a v ≤ U μ q v s0 := by
        simp only [Mb, hmin]
        apply csSup_le ((nonempty_Icc.mpr han).image _)
        rintro _ ⟨s, hs, rfl⟩
        exact hs0_max s hs
      exact ⟨s0, hs0_mem.1, le_trans hMb_nn hMb_le⟩
  have hP_meas : MeasurableSet P := by
    rw [hP_eq]
    refine (measurableSet_Ici.preimage measurable_fst).inter ?_
    refine MeasurableSet.iUnion fun n => ?_
    exact (measurableSet_Iic.preimage measurable_fst).inter
      (measurableSet_Ici.preimage (hMb_meas n (Nat.cast_nonneg n)))
  -- Purchase time function tFun
  let tFun : ℝ × ℝ → ℝ := fun p =>
    if 0 ≤ p.1 then
      match purchaseTime μ q p.1 p.2 with
      | some t => t
      | none => 0
    else 0
  have htFun_meas : Measurable tFun := by
    apply measurable_of_Iic
    intro b
    by_cases hb : 0 ≤ b
    · have hset : tFun ⁻¹' Iic b =
          Pᶜ ∪ (P ∩ {p : ℝ × ℝ | p.1 ≤ b} ∩ {p : ℝ × ℝ | Mb b p.1 p.2 = M p.1 p.2}) := by
        ext ⟨a, v⟩
        simp only [mem_preimage, mem_Iic, mem_union, mem_compl_iff, mem_inter_iff, mem_ofPred_eq]
        by_cases hp : (a, v) ∈ P
        · simp only [hp, not_true_eq_false, false_or, true_and]
          obtain ⟨ha, hex⟩ := hp
          obtain ⟨t, ht⟩ := hex
          have hpt : purchaseTime μ q a v = some t :=
            (buyer_problem_solvable hμ hq ha v).2 t |>.mpr ht
          have htFun_eq : tFun (a, v) = t := by simp [tFun, ha, hpt]
          rw [htFun_eq]
          have hM_eq : M a v = U μ q v t := by
            simp only [M, max_eq_left ha]
            apply le_antisymm
            · apply csSup_le (nonempty_Ici.image _)
              rintro _ ⟨s, hs, rfl⟩
              exact ht.2.2.1 s hs
            · exact le_csSup (bddAbove_U_on hμ hq (fun _ hx => le_trans ha hx) v) ⟨t, ht.1, rfl⟩
          constructor
          · intro htb
            have hab : a ≤ b := le_trans ht.1 htb
            refine ⟨hab, ?_⟩
            have hmin : max (min a b) 0 = a := by rw [min_eq_left hab, max_eq_left ha]
            rw [hM_eq]
            simp only [Mb, hmin]
            apply le_antisymm
            · apply csSup_le ((nonempty_Icc.mpr hab).image _)
              rintro _ ⟨s, hs, rfl⟩
              exact ht.2.2.1 s hs.1
            · exact le_csSup (bddAbove_U_on hμ hq (fun _ hx => le_trans ha hx.1) v)
                ⟨t, ⟨ht.1, htb⟩, rfl⟩
          · rintro ⟨hab, hMb_eq⟩
            have hmin : max (min a b) 0 = a := by rw [min_eq_left hab, max_eq_left ha]
            have hIcc_sub : Icc a b ⊆ Ici 0 := fun _ hx => le_trans ha hx.1
            obtain ⟨s0, hs0_mem, hs0_max⟩ := exists_max_on_Icc_of_usc hab
              ((upperSemicontinuousOn_U hq v).mono hIcc_sub)
              (bddAbove_U_on hμ hq hIcc_sub v)
            have hMb_le : Mb b a v ≤ U μ q v s0 := by
              simp only [Mb, hmin]
              apply csSup_le ((nonempty_Icc.mpr hab).image _)
              rintro _ ⟨s, hs, rfl⟩
              exact hs0_max s hs
            have hU_ge : U μ q v t ≤ U μ q v s0 := by linarith
            by_contra hgt
            push Not at hgt
            have hs0_lt : s0 < t := lt_of_le_of_lt hs0_mem.2 hgt
            have := ht.2.2.2 s0 hs0_mem.1 hs0_lt
            linarith
        · have htFun0 : tFun (a, v) = 0 := by
            by_cases ha : 0 ≤ a
            · have hnone : purchaseTime μ q a v = none := by
                cases hpt : purchaseTime μ q a v with
                | none => rfl
                | some t =>
                  exfalso
                  exact hp ⟨ha, t, (buyer_problem_solvable hμ hq ha v).2 t |>.mp hpt⟩
              simp [tFun, ha, hnone]
            · simp [tFun, ha]
          simp [hp, htFun0, hb]
      rw [hset]
      refine hP_meas.compl.union ((hP_meas.inter (measurableSet_Iic.preimage measurable_fst)).inter ?_)
      exact measurableSet_eq_fun (hMb_meas b hb) hM_meas
    · push Not at hb
      have hset : tFun ⁻¹' Iic b = ∅ := by
        ext ⟨a, v⟩
        simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
        have htFun_nn : 0 ≤ tFun (a, v) := by
          by_cases ha : 0 ≤ a
          · simp only [tFun, if_pos ha]
            cases hpt : purchaseTime μ q a v with
            | none => exact le_rfl
            | some t =>
              exact le_trans ha ((buyer_problem_solvable hμ hq ha v).2 t |>.mp hpt).1
          · simp [tFun, ha]
        linarith
      rw [hset]
      exact MeasurableSet.empty
  -- Assemble Ψ
  let q0 : ℝ → ℝ := fun t => if 0 ≤ t then q t else 0
  have hq0_meas : Measurable q0 := measurable_admissible_zero hq
  let Ψ : ℝ × ℝ → ℝ≥0∞ :=
    P.indicator (fun p => ENNReal.ofReal (Real.exp (-δ * tFun p) * q0 (tFun p)))
  refine ⟨Ψ, ?_, ?_⟩
  · apply Measurable.indicator _ hP_meas
    exact ENNReal.measurable_ofReal.comp
      ((Real.continuous_exp.measurable.comp (measurable_const.mul htFun_meas)).mul
        (hq0_meas.comp htFun_meas))
  · intro a v ha
    unfold rev
    cases hpt : purchaseTime μ q a v with
    | none =>
      have hnotP : (a, v) ∉ P := by
        rintro ⟨_, t, ht⟩
        have := (buyer_problem_solvable hμ hq ha v).2 t |>.mpr ht
        rw [hpt] at this
        cases this
      simp [Ψ, indicator_of_notMem hnotP]
    | some t =>
      have ht : IsPurchase μ q a v t := (buyer_problem_solvable hμ hq ha v).2 t |>.mp hpt
      have hmemP : (a, v) ∈ P := ⟨ha, t, ht⟩
      have ht_nn : 0 ≤ t := le_trans ha ht.1
      simp [Ψ, indicator_of_mem hmemP, tFun, q0, ha, hpt, ht_nn]

/-! ### Shift identity for `shiftedPolicy` -/

private lemma rev_shiftedPolicy_eq {vbar δ μ T : ℝ} (hμ : 0 < μ) (hT : 0 < T)
    {p : ℝ → ℝ} (hp : IsAdmissible vbar p) {t0 τ : ℝ} (ht0 : 0 ≤ t0) (hτ : 0 ≤ τ) (v : ℝ) :
    rev δ μ (shiftedPolicy p T t0) τ v =
      Real.exp (δ * t0) * rev δ μ (phat p T) (τ + t0) v := by
  have hphat_adm : IsAdmissible vbar (phat p T) := by
    have h0 := (phat_feasible hT hp).1 0 le_rfl
    have heq : shiftedPolicy p T 0 = phat p T := by ext t; simp [shiftedPolicy]
    rwa [heq] at h0
  have hshift_adm : IsAdmissible vbar (shiftedPolicy p T t0) := (phat_feasible hT hp).1 t0 ht0
  have hU_rel : ∀ t : ℝ,
      U μ (shiftedPolicy p T t0) v t = Real.exp (μ * t0) * U μ (phat p T) v (t + t0) := by
    intro t
    unfold U shiftedPolicy
    rw [← mul_assoc, ← Real.exp_add]
    congr 2; ring
  have hisP_iff : ∀ t : ℝ,
      IsPurchase μ (shiftedPolicy p T t0) τ v t ↔ IsPurchase μ (phat p T) (τ + t0) v (t + t0) := by
    intro t
    have hpos : 0 < Real.exp (μ * t0) := Real.exp_pos _
    unfold IsPurchase
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨by linarith, ?_, ?_, ?_⟩
      · rw [hU_rel t] at h2; exact nonneg_of_mul_nonneg_right h2 hpos
      · intro s hs
        have := h3 (s - t0) (by linarith)
        rw [hU_rel (s - t0), hU_rel t, sub_add_cancel] at this
        exact le_of_mul_le_mul_left this hpos
      · intro s hs hlt
        have := h4 (s - t0) (by linarith) (by linarith)
        rw [hU_rel (s - t0), hU_rel t, sub_add_cancel] at this
        exact lt_of_mul_lt_mul_left this hpos.le
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨by linarith, ?_, ?_, ?_⟩
      · rw [hU_rel t]; exact mul_nonneg hpos.le h2
      · intro s hs
        rw [hU_rel s, hU_rel t]
        exact mul_le_mul_of_nonneg_left (h3 (s + t0) (by linarith)) hpos.le
      · intro s hs hlt
        rw [hU_rel s, hU_rel t]
        exact mul_lt_mul_of_pos_left (h4 (s + t0) (by linarith) (by linarith)) hpos
  unfold rev
  cases hpt : purchaseTime μ (phat p T) (τ + t0) v with
  | none =>
    have hnone : purchaseTime μ (shiftedPolicy p T t0) τ v = none := by
      cases hpt2 : purchaseTime μ (shiftedPolicy p T t0) τ v with
      | none => rfl
      | some t =>
        exfalso
        have ht := (buyer_problem_solvable hμ hshift_adm hτ v).2 t |>.mp hpt2
        have ht' := (hisP_iff t).mp ht
        have := (buyer_problem_solvable hμ hphat_adm (by linarith) v).2 (t + t0) |>.mpr ht'
        rw [hpt] at this
        cases this
    simp [hnone]
  | some s =>
    have hs := (buyer_problem_solvable hμ hphat_adm (by linarith) v).2 s |>.mp hpt
    have hs' : IsPurchase μ (shiftedPolicy p T t0) τ v (s - t0) := by
      rw [hisP_iff (s - t0), sub_add_cancel]; exact hs
    have hpt2 : purchaseTime μ (shiftedPolicy p T t0) τ v = some (s - t0) :=
      (buyer_problem_solvable hμ hshift_adm hτ v).2 (s - t0) |>.mpr hs'
    rw [hpt2]
    dsimp only [shiftedPolicy]
    rw [sub_add_cancel, ← mul_assoc, ← Real.exp_add]
    congr 2; ring

/-! ### Helper bounds on `R0` and `R` -/

private lemma R0_le_vbar (I : ProblemInstance) :
    R0 I.vbar I.F I.δ I.μ ≤ ENNReal.ofReal I.vbar := by
  have hμ : 0 < I.μ := lt_of_le_of_lt I.δ_nonneg I.δ_lt_μ
  unfold R0
  refine iSup₂_le fun p hp => ?_
  unfold Rev0
  calc ∫⁻ v, ENNReal.ofReal (rev I.δ I.μ p 0 v) ∂I.F
      ≤ ∫⁻ _v, ENNReal.ofReal I.vbar ∂I.F := by
        apply lintegral_mono
        intro v
        apply ENNReal.ofReal_le_ofReal
        unfold rev
        cases hpt : purchaseTime I.μ p 0 v with
        | none => exact I.vbar_nonneg
        | some t =>
          have ht := (buyer_problem_solvable hμ hp le_rfl v).2 t |>.mp hpt
          have hpt_le : p t ≤ I.vbar := (hp.2.1 t ht.1).2
          have hpt_nn : 0 ≤ p t := (hp.2.1 t ht.1).1
          have hexp_le : Real.exp (-I.δ * t) ≤ 1 := by
            rw [Real.exp_le_one_iff]; nlinarith [I.δ_nonneg, ht.1]
          calc Real.exp (-I.δ * t) * p t
              ≤ 1 * I.vbar := mul_le_mul hexp_le hpt_le hpt_nn zero_le_one
            _ = I.vbar := one_mul _
    _ = ENNReal.ofReal I.vbar * I.F univ := lintegral_const _
    _ = ENNReal.ofReal I.vbar := by rw [I.F_prob.measure_univ, mul_one]

private lemma exp_lintegral_le_one (I : ProblemInstance) :
    (∫⁻ τ, ENNReal.ofReal (Real.exp (-I.δ * τ)) ∂I.G) ≤ 1 := by
  have hle : ∀ᵐ τ ∂I.G, ENNReal.ofReal (Real.exp (-I.δ * τ)) ≤ 1 := by
    have hae : ∀ᵐ τ ∂I.G, 0 ≤ τ := by
      rw [ae_iff]
      exact measure_mono_null (fun τ h => not_le.mp h) I.G_supp
    filter_upwards [hae] with τ hτ
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    rw [Real.exp_le_one_iff]
    nlinarith [I.δ_nonneg]
  calc ∫⁻ τ, ENNReal.ofReal (Real.exp (-I.δ * τ)) ∂I.G
      ≤ ∫⁻ _τ, (1 : ℝ≥0∞) ∂I.G := lintegral_mono_ae hle
    _ = 1 * I.G univ := lintegral_const _
    _ = I.G univ := one_mul _
    _ ≤ 1 := I.G_mass

/-! ### Case `0 < I.δ` -/

private lemma bound_of_delta_pos (I : ProblemInstance) (hδ : 0 < I.δ) :
    R I ≤ ENNReal.ofReal voBound * Ruo I := by
  have hμ : 0 < I.μ := lt_of_le_of_lt I.δ_nonneg I.δ_lt_μ
  have hopt := optimal_c
  have hc_mem : cStar ∈ Ioo (0 : ℝ) 1 := hopt.1
  have hc0 : 0 < cStar := hc_mem.1
  have hc1 : cStar < 1 := hc_mem.2
  have hvo_eq : ratioBound cStar = voBound := hopt.2.2.1
  have hlog_pos : 0 < Real.log (1 / cStar) := Real.log_pos ((one_lt_div hc0).mpr hc1)
  set T : ℝ := Real.log (1 / cStar) / I.δ with hT_def
  have hT : 0 < T := div_pos hlog_pos hδ
  set κ : ℝ := (1 - cStar) / (2 * Real.log (1 / cStar)) with hκ_def
  have hκ_pos : 0 < κ := by positivity
  set E : ℝ≥0∞ := ∫⁻ τ, ENNReal.ofReal (Real.exp (-I.δ * τ)) ∂I.G with hE_def
  have : IsProbabilityMeasure I.F := I.F_prob
  have hG_fin : IsFiniteMeasure I.G := ⟨lt_of_le_of_lt I.G_mass ENNReal.one_lt_top⟩
  have hIcc_fin : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) (2 * T))) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
  have hae_G : ∀ᵐ τ ∂I.G, 0 ≤ τ := by
    rw [ae_iff]
    exact measure_mono_null (fun τ h => not_le.mp h) I.G_supp
  -- Step 1: For every admissible p, ∫ RuoTau p T τ dG ≤ Ruo I
  have hRuoTau_le : ∀ p : ℝ → ℝ, IsAdmissible I.vbar p →
      (∫⁻ τ, RuoTau I.F I.δ I.μ p T τ ∂I.G) ≤ Ruo I := by
    intro p hp
    have hphat_adm : IsAdmissible I.vbar (phat p T) := by
      have h0 := (phat_feasible hT hp).1 0 le_rfl
      have heq : shiftedPolicy p T 0 = phat p T := by ext t; simp [shiftedPolicy]
      rwa [heq] at h0
    obtain ⟨Ψ, hΨ_meas, hΨ_eq⟩ := exists_measurable_rev_eq (δ := I.δ) hμ hphat_adm
    let Φ' : ℝ × ℝ → ℝ≥0∞ := fun x =>
      ∫⁻ v, ENNReal.ofReal (Real.exp (I.δ * x.1)) * Ψ (x.2 + x.1, v) ∂I.F
    have hΦ'_meas : Measurable Φ' := by
      have hjoint : Measurable (fun z : (ℝ × ℝ) × ℝ =>
          ENNReal.ofReal (Real.exp (I.δ * z.1.1)) * Ψ (z.1.2 + z.1.1, z.2)) := by
        have h1 : Measurable (fun z : (ℝ × ℝ) × ℝ => ENNReal.ofReal (Real.exp (I.δ * z.1.1))) :=
          ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
            (measurable_const.mul (measurable_fst.comp measurable_fst)))
        have h2 : Measurable (fun z : (ℝ × ℝ) × ℝ => (z.1.2 + z.1.1, z.2)) :=
          ((measurable_snd.comp measurable_fst).add (measurable_fst.comp measurable_fst)).prodMk
            measurable_snd
        exact h1.mul (hΨ_meas.comp h2)
      exact hjoint.lintegral_prod_right'
    have hΦ'_eq : ∀ t0 τ : ℝ, 0 ≤ t0 → 0 ≤ τ →
        Φ' (t0, τ) = ∫⁻ v, ENNReal.ofReal (rev I.δ I.μ (shiftedPolicy p T t0) τ v) ∂I.F := by
      intro t0 τ ht0 hτ
      dsimp only [Φ']
      congr 1; ext v
      rw [hΨ_eq (τ + t0) v (by linarith), ← ENNReal.ofReal_mul (Real.exp_nonneg _),
        rev_shiftedPolicy_eq hμ hT hp ht0 hτ v]
    unfold RuoTau
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hcongr1 :
        (∫⁻ τ, (∫⁻ t0 in Icc 0 (2 * T),
            ∫⁻ v, ENNReal.ofReal (rev I.δ I.μ (shiftedPolicy p T t0) τ v) ∂I.F) ∂I.G) =
          ∫⁻ τ, (∫⁻ t0 in Icc 0 (2 * T), Φ' (t0, τ)) ∂I.G := by
      apply lintegral_congr_ae
      filter_upwards [hae_G] with τ hτ
      exact setLIntegral_congr_fun measurableSet_Icc fun t0 ht0 => (hΦ'_eq t0 τ ht0.1 hτ).symm
    rw [hcongr1]
    have hswap_meas : Measurable (Function.uncurry fun τ t0 => Φ' (t0, τ)) :=
      hΦ'_meas.comp measurable_swap
    rw [lintegral_lintegral_swap hswap_meas.aemeasurable]
    have hcongr2 :
        (∫⁻ t0 in Icc 0 (2 * T), ∫⁻ τ, Φ' (t0, τ) ∂I.G) =
          ∫⁻ t0 in Icc 0 (2 * T), RevUO I.F I.G I.δ I.μ (shiftedPolicy p T t0) := by
      apply setLIntegral_congr_fun measurableSet_Icc
      intro t0 ht0
      unfold RevUO
      apply lintegral_congr_ae
      filter_upwards [hae_G] with τ hτ
      exact hΦ'_eq t0 τ ht0.1 hτ
    rw [hcongr2]
    have hle_Ruo :
        (∫⁻ t0 in Icc 0 (2 * T), RevUO I.F I.G I.δ I.μ (shiftedPolicy p T t0)) ≤
          ∫⁻ _t0 in Icc 0 (2 * T), Ruo I := by
      apply setLIntegral_mono' measurableSet_Icc
      intro t0 ht0
      exact le_iSup₂_of_le (shiftedPolicy p T t0) ((phat_feasible hT hp).1 t0 ht0.1) le_rfl
    calc ENNReal.ofReal (1 / (2 * T)) *
            ∫⁻ t0 in Icc 0 (2 * T), RevUO I.F I.G I.δ I.μ (shiftedPolicy p T t0)
        ≤ ENNReal.ofReal (1 / (2 * T)) * ∫⁻ _t0 in Icc 0 (2 * T), Ruo I :=
          mul_le_mul_right hle_Ruo _
      _ = ENNReal.ofReal (1 / (2 * T)) * (Ruo I * ENNReal.ofReal (2 * T)) := by
          rw [setLIntegral_const, Real.volume_Icc, sub_zero]
      _ = (ENNReal.ofReal (1 / (2 * T)) * ENNReal.ofReal (2 * T)) * Ruo I := by ring
      _ = Ruo I := by
          rw [← ENNReal.ofReal_mul (by positivity), one_div_mul_cancel (by positivity),
            ENNReal.ofReal_one, one_mul]
  -- Step 2: Integrate Lemma 3 over τ ∂I.G for any admissible p
  have hRev0_bound : ∀ p : ℝ → ℝ, IsAdmissible I.vbar p →
      ENNReal.ofReal κ * Rev0 I.F I.δ I.μ p * E ≤
        Ruo I + ENNReal.ofReal (κ * cStar) * R I := by
    intro p hp
    have hpt : ∀ᵐ τ ∂I.G,
        ENNReal.ofReal κ * Rev0 I.F I.δ I.μ p * ENNReal.ofReal (Real.exp (-I.δ * τ)) ≤
          RuoTau I.F I.δ I.μ p T τ +
            ENNReal.ofReal (κ * cStar) * R0 I.vbar I.F I.δ I.μ *
              ENNReal.ofReal (Real.exp (-I.δ * τ)) := by
      filter_upwards [hae_G] with τ hτ
      have h3 := lemma_3 I hδ hc_mem hp hτ
      have h1 : ENNReal.ofReal (κ * Real.exp (-I.δ * τ)) =
          ENNReal.ofReal κ * ENNReal.ofReal (Real.exp (-I.δ * τ)) :=
        ENNReal.ofReal_mul hκ_pos.le
      have h2 : ENNReal.ofReal (κ * cStar * Real.exp (-I.δ * τ)) =
          ENNReal.ofReal (κ * cStar) * ENNReal.ofReal (Real.exp (-I.δ * τ)) :=
        ENNReal.ofReal_mul (by positivity)
      rw [← hκ_def, ← hT_def, h1, h2] at h3
      calc ENNReal.ofReal κ * Rev0 I.F I.δ I.μ p * ENNReal.ofReal (Real.exp (-I.δ * τ))
          = ENNReal.ofReal κ * ENNReal.ofReal (Real.exp (-I.δ * τ)) * Rev0 I.F I.δ I.μ p := by ring
        _ ≤ RuoTau I.F I.δ I.μ p T τ +
              ENNReal.ofReal (κ * cStar) * ENNReal.ofReal (Real.exp (-I.δ * τ)) *
                R0 I.vbar I.F I.δ I.μ := h3
        _ = RuoTau I.F I.δ I.μ p T τ +
              ENNReal.ofReal (κ * cStar) * R0 I.vbar I.F I.δ I.μ *
                ENNReal.ofReal (Real.exp (-I.δ * τ)) := by ring
    have hint := lintegral_mono_ae hpt
    have hmeas_exp : Measurable (fun τ : ℝ => ENNReal.ofReal (Real.exp (-I.δ * τ))) :=
      ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp (by fun_prop))
    have hmeas_rhs2 : Measurable (fun τ : ℝ =>
        ENNReal.ofReal (κ * cStar) * R0 I.vbar I.F I.δ I.μ *
          ENNReal.ofReal (Real.exp (-I.δ * τ))) :=
      measurable_const.mul hmeas_exp
    rw [lintegral_const_mul _ hmeas_exp, lintegral_add_right _ hmeas_rhs2,
      lintegral_const_mul _ hmeas_exp] at hint
    have hR_def : R0 I.vbar I.F I.δ I.μ * E = R I := rfl
    calc ENNReal.ofReal κ * Rev0 I.F I.δ I.μ p * E
        ≤ (∫⁻ τ, RuoTau I.F I.δ I.μ p T τ ∂I.G) +
            ENNReal.ofReal (κ * cStar) * R0 I.vbar I.F I.δ I.μ * E := hint
      _ ≤ Ruo I + ENNReal.ofReal (κ * cStar) * R I := by
          rw [mul_assoc, hR_def]
          exact add_le_add_left (hRuoTau_le p hp) _
  -- Step 3: Take supremum over admissible p
  have hR_bound : ENNReal.ofReal κ * R I ≤ Ruo I + ENNReal.ofReal (κ * cStar) * R I := by
    have hsup : ENNReal.ofReal κ * R I =
        ⨆ (p : ℝ → ℝ) (_ : IsAdmissible I.vbar p), ENNReal.ofReal κ * Rev0 I.F I.δ I.μ p * E := by
      unfold R R0
      rw [← hE_def, ← mul_assoc, ENNReal.mul_iSup, ENNReal.iSup_mul]
      congr 1; ext p
      rw [ENNReal.mul_iSup, ENNReal.iSup_mul]
    rw [hsup]
    exact iSup₂_le hRev0_bound
  -- Step 4: Cancel the finite term ENNReal.ofReal (κ * cStar) * R I and multiply by voBound
  have hR_ne_top : R I ≠ ⊤ := by
    unfold R
    have h1 : R0 I.vbar I.F I.δ I.μ ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt (R0_le_vbar I) ENNReal.ofReal_lt_top)
    have h2 : (∫⁻ τ, ENNReal.ofReal (Real.exp (-I.δ * τ)) ∂I.G) ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt (exp_lintegral_le_one I) ENNReal.one_lt_top)
    exact ENNReal.mul_ne_top h1 h2
  have hκ_split : ENNReal.ofReal κ =
      ENNReal.ofReal (κ * (1 - cStar)) + ENNReal.ofReal (κ * cStar) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  have hcancel : ENNReal.ofReal (κ * (1 - cStar)) * R I ≤ Ruo I := by
    rw [hκ_split, add_mul] at hR_bound
    exact (ENNReal.add_le_add_iff_right (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hR_ne_top)).mp
      hR_bound
  have hprod_one : ENNReal.ofReal voBound * ENNReal.ofReal (κ * (1 - cStar)) = 1 := by
    rw [← hvo_eq, ratioBound, ← ENNReal.ofReal_mul (by positivity)]
    have hval : 2 * Real.log (1 / cStar) / (1 - cStar) ^ 2 * (κ * (1 - cStar)) = 1 := by
      rw [hκ_def]
      have h1 : 1 - cStar ≠ 0 := by linarith
      field_simp [hlog_pos.ne', h1]
    rw [hval, ENNReal.ofReal_one]
  calc R I = 1 * R I := (one_mul _).symm
    _ = (ENNReal.ofReal voBound * ENNReal.ofReal (κ * (1 - cStar))) * R I := by rw [hprod_one]
    _ = ENNReal.ofReal voBound * (ENNReal.ofReal (κ * (1 - cStar)) * R I) := by ring
    _ ≤ ENNReal.ofReal voBound * Ruo I := mul_le_mul_right hcancel _

/-! ### Case `I.δ = 0` via `δ' → 0⁺` -/

private lemma bound_of_delta_zero (I : ProblemInstance) (hδ0 : I.δ = 0) :
    R I ≤ ENNReal.ofReal voBound * Ruo I := by
  have hμ : 0 < I.μ := by linarith [I.δ_lt_μ]
  let δseq : ℕ → ℝ := fun n => I.μ / ((n : ℝ) + 2)
  have hδ_pos : ∀ n : ℕ, 0 < δseq n := fun n => by positivity
  have hδ_lt : ∀ n : ℕ, δseq n < I.μ := fun n => by
    dsimp only [δseq]
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
    nlinarith
  have hδ_anti : Antitone δseq := by
    intro m n hmn
    dsimp only [δseq]
    exact div_le_div_of_nonneg_left hμ.le (by positivity) (by gcongr)
  have hδ_tend : Tendsto δseq atTop (𝓝 0) := by
    have hnat : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact tendsto_const_nhds.div_atTop hnat
  let In : ℕ → ProblemInstance := fun n =>
    { I with
      δ := δseq n
      δ_nonneg := (hδ_pos n).le
      δ_lt_μ := hδ_lt n }
  -- Step 1: Ruo (In n) ≤ Ruo I for every n
  have hRuo_le : ∀ n : ℕ, Ruo (In n) ≤ Ruo I := by
    intro n
    unfold Ruo
    refine iSup₂_le fun q hq => le_iSup₂_of_le q hq ?_
    unfold RevUO
    have hae_G : ∀ᵐ τ ∂I.G, 0 ≤ τ := by
      rw [ae_iff]
      exact measure_mono_null (fun τ h => not_le.mp h) I.G_supp
    apply lintegral_mono_ae
    filter_upwards [hae_G] with τ hτ
    apply lintegral_mono
    intro v
    apply ENNReal.ofReal_le_ofReal
    unfold rev
    cases hpt : purchaseTime I.μ q τ v with
    | none => exact le_rfl
    | some t =>
      dsimp only
      have ht := (buyer_problem_solvable hμ hq hτ v).2 t |>.mp hpt
      have ht0 : 0 ≤ t := le_trans hτ ht.1
      have hqt_nn : 0 ≤ q t := (hq.2.1 t ht0).1
      rw [hδ0, neg_zero, zero_mul, Real.exp_zero, one_mul]
      have hexp_le : Real.exp (-(δseq n) * t) ≤ 1 := by
        rw [Real.exp_le_one_iff]; nlinarith [hδ_pos n]
      calc Real.exp (-(δseq n) * t) * q t ≤ 1 * q t := mul_le_mul_of_nonneg_right hexp_le hqt_nn
        _ = q t := one_mul _
  -- Step 2: For every n, R (In n) ≤ ofReal voBound * Ruo I
  have hR_In : ∀ n : ℕ, R (In n) ≤ ENNReal.ofReal voBound * Ruo I := fun n =>
    le_trans (bound_of_delta_pos (In n) (hδ_pos n)) (mul_le_mul_right (hRuo_le n) _)
  -- Step 3: Monotone convergence for Rev0 and exp-integral
  have hae_G : ∀ᵐ τ ∂I.G, 0 ≤ τ := by
    rw [ae_iff]
    exact measure_mono_null (fun τ h => not_le.mp h) I.G_supp
  let Eseq : ℕ → ℝ≥0∞ := fun n => ∫⁻ τ, ENNReal.ofReal (Real.exp (-(δseq n) * τ)) ∂I.G
  let E0 : ℝ≥0∞ := ∫⁻ τ, ENNReal.ofReal (Real.exp (-I.δ * τ)) ∂I.G
  have hE_sup : (⨆ n : ℕ, Eseq n) = E0 := by
    have hmeas : ∀ n : ℕ, Measurable (fun τ : ℝ =>
        if 0 ≤ τ then ENNReal.ofReal (Real.exp (-(δseq n) * τ)) else 0) := fun n =>
      Measurable.ite measurableSet_Ici
        (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp (by fun_prop)))
        measurable_const
    have hmono : Monotone (fun n τ =>
        if 0 ≤ τ then ENNReal.ofReal (Real.exp (-(δseq n) * τ)) else 0) := by
      intro m n hmn τ
      by_cases hτ : 0 ≤ τ
      · simp only [if_pos hτ]
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith [hδ_anti hmn]))
      · simp [hτ]
    have hcongr_n : ∀ n : ℕ, Eseq n =
        ∫⁻ τ, (if 0 ≤ τ then ENNReal.ofReal (Real.exp (-(δseq n) * τ)) else 0) ∂I.G := by
      intro n
      apply lintegral_congr_ae
      filter_upwards [hae_G] with τ hτ
      simp [hτ]
    simp_rw [hcongr_n]
    rw [← lintegral_iSup hmeas hmono]
    apply lintegral_congr_ae
    filter_upwards [hae_G] with τ hτ
    simp only [if_pos hτ, hδ0, neg_zero, zero_mul, Real.exp_zero, ENNReal.ofReal_one]
    apply le_antisymm
    · refine iSup_le fun n => ?_
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr (by nlinarith [hδ_pos n]))
    · have htend : Tendsto (fun n : ℕ => ENNReal.ofReal (Real.exp (-(δseq n) * τ))) atTop
          (𝓝 (ENNReal.ofReal (Real.exp (-0 * τ)))) :=
        (ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp
          (continuous_neg.comp continuous_id |>.mul continuous_const))).tendsto 0 |>.comp hδ_tend
      simp only [neg_zero, zero_mul, Real.exp_zero, ENNReal.ofReal_one] at htend
      exact le_of_tendsto htend (Eventually.of_forall fun n => le_iSup (fun k =>
        ENNReal.ofReal (Real.exp (-(δseq k) * τ))) n)
  -- For any admissible p, Rev0 I.F 0 I.μ p * E0 ≤ ofReal voBound * Ruo I
  have hRev0_le : ∀ p : ℝ → ℝ, IsAdmissible I.vbar p →
      Rev0 I.F I.δ I.μ p * E0 ≤ ENNReal.ofReal voBound * Ruo I := by
    intro p hp
    have hRev0_sup : (⨆ n : ℕ, Rev0 I.F (δseq n) I.μ p) = Rev0 I.F I.δ I.μ p := by
      have hmeas : ∀ n : ℕ, Measurable (fun v : ℝ => ENNReal.ofReal (rev (δseq n) I.μ p 0 v)) := by
        intro n
        obtain ⟨Ψ, hΨ_meas, hΨ_eq⟩ := exists_measurable_rev_eq (δ := δseq n) hμ hp
        have heq : (fun v : ℝ => ENNReal.ofReal (rev (δseq n) I.μ p 0 v)) =
            fun v : ℝ => Ψ (0, v) := by
          ext v; exact (hΨ_eq 0 v le_rfl).symm
        rw [heq]
        exact hΨ_meas.comp (measurable_const.prodMk measurable_id)
      have hmono : Monotone (fun n v => ENNReal.ofReal (rev (δseq n) I.μ p 0 v)) := by
        intro m n hmn v
        apply ENNReal.ofReal_le_ofReal
        unfold rev
        cases hpt : purchaseTime I.μ p 0 v with
        | none => exact le_rfl
        | some t =>
          have ht := (buyer_problem_solvable hμ hp le_rfl v).2 t |>.mp hpt
          have hpt_nn : 0 ≤ p t := (hp.2.1 t ht.1).1
          exact mul_le_mul_of_nonneg_right
            (Real.exp_le_exp.mpr (by nlinarith [hδ_anti hmn, ht.1])) hpt_nn
      unfold Rev0
      rw [← lintegral_iSup hmeas hmono]
      congr 1; ext v
      unfold rev
      cases hpt : purchaseTime I.μ p 0 v with
      | none => simp
      | some t =>
        dsimp only
        have ht := (buyer_problem_solvable hμ hp le_rfl v).2 t |>.mp hpt
        have hpt_nn : 0 ≤ p t := (hp.2.1 t ht.1).1
        rw [hδ0, neg_zero, zero_mul, Real.exp_zero, one_mul]
        apply le_antisymm
        · refine iSup_le fun n => ENNReal.ofReal_le_ofReal ?_
          have hexp_le : Real.exp (-(δseq n) * t) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by nlinarith [hδ_pos n, ht.1])
          calc Real.exp (-(δseq n) * t) * p t ≤ 1 * p t := mul_le_mul_of_nonneg_right hexp_le hpt_nn
            _ = p t := one_mul _
        · have htend : Tendsto (fun n : ℕ => ENNReal.ofReal (Real.exp (-(δseq n) * t) * p t))
              atTop (𝓝 (ENNReal.ofReal (Real.exp (-0 * t) * p t))) :=
            (ENNReal.continuous_ofReal.comp ((Real.continuous_exp.comp
              (continuous_neg.comp continuous_id |>.mul continuous_const)).mul
              continuous_const)).tendsto 0 |>.comp hδ_tend
          simp only [neg_zero, zero_mul, Real.exp_zero, one_mul] at htend
          exact le_of_tendsto htend (Eventually.of_forall fun n => le_iSup (fun k =>
            ENNReal.ofReal (Real.exp (-(δseq k) * t) * p t)) n)
    rw [← hRev0_sup, ← hE_sup, ENNReal.iSup_mul]
    refine iSup_le fun m => ?_
    rw [ENNReal.mul_iSup]
    refine iSup_le fun n => ?_
    let k := max m n
    have hRev_mk : Rev0 I.F (δseq m) I.μ p ≤ Rev0 I.F (δseq k) I.μ p := by
      unfold Rev0
      apply lintegral_mono
      intro v
      apply ENNReal.ofReal_le_ofReal
      unfold rev
      cases hpt : purchaseTime I.μ p 0 v with
      | none => exact le_rfl
      | some t =>
        have ht := (buyer_problem_solvable hμ hp le_rfl v).2 t |>.mp hpt
        exact mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (by nlinarith [hδ_anti (le_max_left m n), ht.1]))
          (hp.2.1 t ht.1).1
    have hE_nk : Eseq n ≤ Eseq k := by
      apply lintegral_mono_ae
      filter_upwards [hae_G] with τ hτ
      exact ENNReal.ofReal_le_ofReal
        (Real.exp_le_exp.mpr (by nlinarith [hδ_anti (le_max_right m n)]))
    have hR0_k : Rev0 I.F (δseq k) I.μ p ≤ R0 I.vbar I.F (δseq k) I.μ :=
      le_iSup₂_of_le p hp le_rfl
    calc Rev0 I.F (δseq m) I.μ p * Eseq n
        ≤ Rev0 I.F (δseq k) I.μ p * Eseq k := mul_le_mul' hRev_mk hE_nk
      _ ≤ R0 I.vbar I.F (δseq k) I.μ * Eseq k := mul_le_mul_left hR0_k _
      _ = R (In k) := rfl
      _ ≤ ENNReal.ofReal voBound * Ruo I := hR_In k
  -- Step 4: Take supremum over admissible p
  unfold R R0
  rw [ENNReal.iSup_mul]
  refine iSup_le fun p => ?_
  rw [ENNReal.iSup_mul]
  exact iSup_le fun hp => hRev0_le p hp

/-! ### Main Theorem -/

theorem solution :
    (∀ I : ProblemInstance, R I ≤ ENNReal.ofReal voBound * Ruo I) ∧
      VO ≤ ENNReal.ofReal voBound ∧ voBound < 4.911 := by
  have hmain : ∀ I : ProblemInstance, R I ≤ ENNReal.ofReal voBound * Ruo I := by
    intro I
    rcases eq_or_lt_of_le I.δ_nonneg with h0 | hpos
    · exact bound_of_delta_zero I h0.symm
    · exact bound_of_delta_pos I hpos
  have hVO : VO ≤ ENNReal.ofReal voBound := by
    unfold VO VOinst
    refine iSup_le fun I => ?_
    exact ENNReal.div_le_of_le_mul (hmain I)
  exact ⟨hmain, hVO, optimal_c.2.2.2.2.2.2⟩
