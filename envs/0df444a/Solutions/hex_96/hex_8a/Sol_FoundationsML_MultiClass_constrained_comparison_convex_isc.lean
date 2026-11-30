-- Prove2me | solution 1 for FoundationsML.MultiClass.constrained_comparison_convex_isc
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T06:21:40.978141+00:00
-- url     : https://prove2.me/submissions/f2139e74-308f-4838-a3b8-fb7905c87210

import Mathlib

open Finset Filter Topology

namespace ZT8Aux

lemma exists_lt_of_hasDerivAt_neg {h : ℝ → ℝ} {h' : ℝ} (hh : HasDerivAt h h' 0) (hneg : h' < 0)
    {ε : ℝ} (hε : 0 < ε) : ∃ δ, 0 < δ ∧ δ < ε ∧ h δ < h 0 := by
  have hs := (hasDerivAt_iff_tendsto_slope_zero.1 hh).mono_left
    (nhdsWithin_mono _ (fun z (hz : 0 < z) => ne_of_gt hz))
  have hev : ∀ᶠ s in 𝓝[>] (0:ℝ), s⁻¹ • (h (0 + s) - h 0) < 0 := hs (Iio_mem_nhds hneg)
  obtain ⟨s, hs1, hs2⟩ := (hev.and (Ioo_mem_nhdsGT hε)).exists
  refine ⟨s, hs2.1, hs2.2, ?_⟩
  simp only [zero_add, smul_eq_mul] at hs1
  by_contra hc
  push Not at hc
  exact absurd hs1 (not_lt.2 (mul_nonneg (inv_nonneg.2 hs2.1.le) (by linarith)))

lemma deriv_mono {φ : ℝ → ℝ} (hcv : ConvexOn ℝ Set.univ φ) {a b : ℝ} (hab : a ≤ b)
    (ha : DifferentiableAt ℝ φ a) (hb : DifferentiableAt ℝ φ b) : deriv φ a ≤ deriv φ b := by
  rcases hab.eq_or_lt with rfl | h
  · exact le_rfl
  exact (hcv.deriv_le_slope (Set.mem_univ a) (Set.mem_univ b) h ha).trans
    (hcv.slope_le_deriv (Set.mem_univ a) (Set.mem_univ b) h hb)

lemma tangent {φ : ℝ → ℝ} (hcv : ConvexOn ℝ Set.univ φ) {a : ℝ} (ha : DifferentiableAt ℝ φ a)
    (b : ℝ) : φ a + deriv φ a * (b - a) ≤ φ b := by
  rcases lt_trichotomy a b with h | rfl | h
  · have := hcv.deriv_le_slope (Set.mem_univ a) (Set.mem_univ b) h ha
    rw [slope_def_field, le_div_iff₀ (sub_pos.2 h)] at this
    linarith
  · simp
  · have := hcv.slope_le_deriv (Set.mem_univ b) (Set.mem_univ a) h ha
    rw [slope_def_field, div_le_iff₀ (sub_pos.2 h)] at this
    linarith

end ZT8Aux

open ZT8Aux in
theorem solution {K : ℕ} (φ : ℝ → ℝ) (hcv : ConvexOn ℝ Set.univ φ) (hbdd : BddBelow (Set.range φ))
    (hdiff : ∀ z ≤ 0, DifferentiableAt ℝ φ z) (hφ' : deriv φ 0 < 0)
    (q : Fin K → ℝ) (hq : ∀ c, 0 ≤ q c) (hq1 : ∑ c, q c = 1) (i j : Fin K) (hij : q i < q j) :
    ∃ η > 0, ∀ f : Fin K → ℝ, ∑ k, f k = 0 → (∀ k, f k ≤ f i) →
      ∃ g : Fin K → ℝ, ∑ k, g k = 0 ∧
        ∑ c, (1 - q c) * φ (-g c) + η ≤ ∑ c, (1 - q c) * φ (-f c) := by
  classical
  have hne : i ≠ j := fun h => by subst h; exact lt_irrefl _ hij
  have hqle : ∀ c, q c ≤ 1 := fun c => by
    have := single_le_sum (fun k _ => hq k) (mem_univ c); linarith
  have hqij : q i + q j ≤ 1 := by
    have := Finset.sum_le_sum_of_subset_of_nonneg (subset_univ {i, j}) (fun k _ _ => hq k)
    rw [sum_pair hne] at this; linarith
  have hqi1 : 0 < 1 - q i := by linarith [hq i]
  have hφc : Continuous φ := continuousOn_univ.1 (hcv.continuousOn isOpen_univ)
  obtain ⟨B, hB⟩ := hbdd
  have hBφ : ∀ z, B ≤ φ z := fun z => hB ⟨z, rfl⟩
  set W : (Fin K → ℝ) → ℝ := fun g => ∑ c, (1 - q c) * φ (-g c) with hWdef
  have hWB : ∀ g, ∑ c, (1 - q c) * B ≤ W g := fun g => sum_le_sum fun c _ =>
    mul_le_mul_of_nonneg_left (hBφ _) (by linarith [hqle c])
  haveI : Nonempty {g : Fin K → ℝ // ∑ k, g k = 0} := ⟨⟨0, by simp⟩⟩
  set Ws := ⨅ g : {g : Fin K → ℝ // ∑ k, g k = 0}, W g.1
  have hbddW : BddBelow (Set.range fun g : {g : Fin K → ℝ // ∑ k, g k = 0} => W g.1) :=
    ⟨_, by rintro _ ⟨g, rfl⟩; exact hWB g.1⟩
  have hWs_le : ∀ g : Fin K → ℝ, ∑ k, g k = 0 → Ws ≤ W g := fun g hg => ciInf_le hbddW ⟨g, hg⟩
  by_contra hcon
  push Not at hcon
  choose f hfΩ hfmax hfW using fun m : ℕ => hcon (1 / ((m : ℝ) + 1)) (by positivity)
  have hfle : ∀ m : ℕ, W (f m) ≤ Ws + 1 / ((m : ℝ) + 1) := by
    intro m
    have : W (f m) - 1 / ((m : ℝ) + 1) ≤ Ws := le_ciInf fun g => by linarith [hfW m g.1 g.2]
    linarith
  have hfconv : Tendsto (fun m => W (f m)) atTop (𝓝 Ws) := by
    have h := tendsto_const_nhds (x := Ws).add tendsto_one_div_add_atTop_nhds_zero_nat
    rw [add_zero] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun m => hWs_le _ (hfΩ m)) hfle
  -- boundedness of the minimizing sequence
  set S := ∑ c ∈ univ.erase i, (1 - q c) * B
  have hupper : ∀ m, (1 - q i) * φ (-f m i) ≤ Ws + 1 - S := by
    intro m
    have h1 : W (f m) = (1 - q i) * φ (-f m i) + ∑ c ∈ univ.erase i, (1 - q c) * φ (-f m c) :=
      (add_sum_erase _ _ (mem_univ i)).symm
    have h2 : S ≤ ∑ c ∈ univ.erase i, (1 - q c) * φ (-f m c) := sum_le_sum fun c _ =>
      mul_le_mul_of_nonneg_left (hBφ _) (by linarith [hqle c])
    have h3 : 1 / ((m : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]
    linarith [hfle m]
  set U := ((Ws + 1 - S) / (1 - q i) - φ 0) / (-deriv φ 0)
  have hfiU : ∀ m, f m i ≤ U := by
    intro m
    have ht := tangent hcv (hdiff 0 le_rfl) (-f m i)
    have h1 : φ (-f m i) ≤ (Ws + 1 - S) / (1 - q i) := by
      rw [le_div_iff₀ hqi1]; linarith [hupper m]
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  set R := (K : ℝ) * |U|
  have hK1 : (1 : ℝ) ≤ K := by
    have : 0 < K := Fin.pos i
    exact_mod_cast this
  have hbox : ∀ m k, f m k ∈ Set.Icc (-R) R := by
    intro m k
    have hu : f m k ≤ |U| := (hfmax m k).trans ((hfiU m).trans (le_abs_self U))
    constructor
    · have h1 : f m k = -∑ l ∈ univ.erase k, f m l := by
        have := add_sum_erase _ (f m) (mem_univ k)
        rw [hfΩ m] at this; linarith
      have h2 : ∑ l ∈ univ.erase k, f m l ≤ ∑ l ∈ univ.erase k, |U| :=
        sum_le_sum fun l _ => (hfmax m l).trans ((hfiU m).trans (le_abs_self U))
      rw [sum_const, card_erase_of_mem (mem_univ k), card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
      have h3 : ((K - 1 : ℕ) : ℝ) ≤ K := by exact_mod_cast Nat.sub_le K 1
      have h4 := mul_le_mul_of_nonneg_right h3 (abs_nonneg U)
      simp only [R]; linarith
    · simp only [R]; nlinarith [abs_nonneg U]
  have hcomp : IsCompact (Set.univ.pi fun _ : Fin K => Set.Icc (-R) R) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨F, -, ψ, hψ, hFlim⟩ := hcomp.tendsto_subseq (x := f) fun m => by
    simp only [Set.mem_pi, Set.mem_univ, true_implies]; exact hbox m
  have hFk : ∀ k, Tendsto (fun m => f (ψ m) k) atTop (𝓝 (F k)) := fun k =>
    (continuous_apply k).continuousAt.tendsto.comp hFlim
  have hFΩ : ∑ k, F k = 0 := by
    have := tendsto_finsetSum (s := univ) fun k _ => hFk k
    exact tendsto_nhds_unique this (by simp only [hfΩ]; exact tendsto_const_nhds)
  have hFmax : ∀ k, F k ≤ F i := fun k =>
    le_of_tendsto_of_tendsto' (hFk k) (hFk i) fun m => hfmax (ψ m) k
  have hWc : Continuous W := continuous_finsetSum _ fun c _ =>
    continuous_const.mul (hφc.comp (continuous_apply c).neg)
  have hWF : W F = Ws :=
    tendsto_nhds_unique ((hWc.tendsto F).comp hFlim) (hfconv.comp hψ.tendsto_atTop)
  -- it suffices to find g ∈ Ω with W g < W F
  suffices hsuff : ∃ g : Fin K → ℝ, ∑ k, g k = 0 ∧ W g < W F by
    obtain ⟨g, hg, hlt⟩ := hsuff
    linarith [hWs_le g hg]
  have hFi0 : 0 ≤ F i := by
    have h1 : ∑ k, F k ≤ ∑ _k : Fin K, F i := sum_le_sum fun k _ => hFmax k
    rw [hFΩ, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    have : (0 : ℝ) < K := by linarith
    nlinarith
  have hqj1 : 0 ≤ 1 - q j := by linarith [hqle j]
  -- perturbation along e_j - e_i
  set pert : ℝ → Fin K → ℝ := fun δ c => F c + (if c = j then δ else 0) - (if c = i then δ else 0)
  have hpertΩ : ∀ δ, ∑ k, pert δ k = 0 := by
    intro δ
    simp only [pert, sum_sub_distrib, sum_add_distrib, sum_ite_eq', mem_univ, if_true, hFΩ]
    ring
  have hpertW : ∀ δ, W (pert δ) - W F = (1 - q i) * (φ (-F i + δ) - φ (-F i)) +
      (1 - q j) * (φ (-F j - δ) - φ (-F j)) := by
    intro δ
    simp only [hWdef, ← sum_sub_distrib]
    rw [Fintype.sum_eq_add i j hne]
    · simp only [pert, if_neg hne, if_neg hne.symm, if_true]
      ring
    · intro c ⟨hci, hcj⟩
      simp only [pert, if_neg hci, if_neg hcj]
      ring
  have hdi : DifferentiableAt ℝ φ (-F i) := hdiff _ (by linarith)
  have hdi' : deriv φ (-F i) < 0 :=
    (deriv_mono hcv (by linarith) hdi (hdiff 0 le_rfl)).trans_lt hφ'
  rcases (hFmax j).eq_or_lt with heq | hlt
  · -- F j = F i: first-order improvement
    have hdj : DifferentiableAt ℝ φ (-F j) := by rw [heq]; exact hdi
    set h : ℝ → ℝ := fun δ => (1 - q i) * φ (-F i + δ) + (1 - q j) * φ (-F j - δ)
    have hh : HasDerivAt h ((1 - q i) * deriv φ (-F i) - (1 - q j) * deriv φ (-F j)) 0 := by
      have h1 : HasDerivAt (fun δ => φ (-F i + δ)) (deriv φ (-F i)) 0 := by
        have hin : HasDerivAt (fun δ : ℝ => -F i + δ) 1 0 := (hasDerivAt_id (0:ℝ)).const_add (-F i)
        have hout : HasDerivAt φ (deriv φ (-F i)) (-F i + 0) := by
          rw [add_zero]; exact hdi.hasDerivAt
        exact (hout.comp 0 hin).congr_deriv (mul_one _)
      have h2 : HasDerivAt (fun δ => φ (-F j - δ)) (deriv φ (-F j) * -1) 0 := by
        have hin : HasDerivAt (fun δ : ℝ => -F j - δ) (-1) 0 := by
          simpa using (hasDerivAt_id (0:ℝ)).const_sub (-F j)
        have hout : HasDerivAt φ (deriv φ (-F j)) (-F j - 0) := by
          rw [sub_zero]; exact hdj.hasDerivAt
        exact hout.comp 0 hin
      exact ((h1.const_mul (1 - q i)).fun_add (h2.const_mul (1 - q j))).congr_deriv (by ring)
    have hneg : (1 - q i) * deriv φ (-F i) - (1 - q j) * deriv φ (-F j) < 0 := by
      rw [heq]; nlinarith
    obtain ⟨δ, -, -, hδ⟩ := exists_lt_of_hasDerivAt_neg hh hneg one_pos
    refine ⟨pert δ, hpertΩ δ, ?_⟩
    have := hpertW δ
    simp only [h, add_zero, sub_zero] at hδ
    linarith
  · by_cases hφij : φ (-F j) < φ (-F i)
    · -- swap i and j
      refine ⟨F ∘ Equiv.swap i j, by rw [← hFΩ]; exact Equiv.sum_comp (Equiv.swap i j) F, ?_⟩
      have hsw : W (F ∘ Equiv.swap i j) - W F = (q j - q i) * (φ (-F j) - φ (-F i)) := by
        simp only [hWdef, ← sum_sub_distrib]
        rw [Fintype.sum_eq_add i j hne]
        · simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
          ring
        · intro c ⟨hci, hcj⟩
          simp only [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hci hcj, sub_self]
      have : (q j - q i) * (φ (-F j) - φ (-F i)) < 0 :=
        mul_neg_of_pos_of_neg (by linarith) (by linarith)
      linarith
    · push Not at hφij
      have h1 : HasDerivAt (fun δ => φ (-F i + δ)) (deriv φ (-F i)) 0 := by
        have hin : HasDerivAt (fun δ : ℝ => -F i + δ) 1 0 := (hasDerivAt_id (0:ℝ)).const_add (-F i)
        have hout : HasDerivAt φ (deriv φ (-F i)) (-F i + 0) := by
          rw [add_zero]; exact hdi.hasDerivAt
        exact (hout.comp 0 hin).congr_deriv (mul_one _)
      obtain ⟨δ, hδ0, hδε, hδ⟩ := exists_lt_of_hasDerivAt_neg h1 hdi' (sub_pos.2 hlt)
      simp only [add_zero] at hδ
      have hseg : φ (-F j - δ) ≤ φ (-F j) := by
        have := hcv.le_max_of_mem_Icc (Set.mem_univ (-F i)) (Set.mem_univ (-F j))
          (show -F j - δ ∈ Set.Icc (-F i) (-F j) from ⟨by linarith, by linarith⟩)
        rwa [max_eq_right hφij] at this
      refine ⟨pert δ, hpertΩ δ, ?_⟩
      have := hpertW δ
      have k1 : (1 - q i) * (φ (-F i + δ) - φ (-F i)) < 0 :=
        mul_neg_of_pos_of_neg hqi1 (by linarith)
      have k2 : (1 - q j) * (φ (-F j - δ) - φ (-F j)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hqj1 (by linarith)
      linarith
