-- Prove2me | solution 1 for ExplainInfoDesign.conversion_4_1_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:46:02.352325+00:00
-- url     : https://prove2.me/submissions/305911cb-b459-4c38-8dec-0321c1e35a9d

import Mathlib
import Definitions.hex_6a.hex_9a.Def_ExplainInfoDesign_ConvexPartitional
import Definitions.hex_4a.hex_6f.Def_ExplainInfoDesign_Pooling
import Theorems.hex_9b.hex_86.Thm_ExplainInfoDesign_lemma_4_3

open MeasureTheory Set

namespace ExplainInfoDesign.ConvAux

lemma sig_le_one {E : Type*} [MeasurableSpace E] {K : ℕ} (π : Scheme E K) (s : Fin K) (θ : E) :
    π.sig s θ ≤ 1 := by
  have := Finset.single_le_sum (f := fun t => π.sig t θ) (fun t _ => π.sig_nonneg t θ)
    (Finset.mem_univ s)
  simpa [π.sum_sig θ] using this

lemma mem_cube_iff {m : ℕ} (θ : Fin m → ℝ) : θ ∈ cube m ↔ ∀ k, 0 ≤ θ k ∧ θ k ≤ 1 := by
  simp only [cube, mem_Icc, Pi.le_def, Pi.zero_apply, Pi.one_apply]
  exact ⟨fun h k => ⟨h.1 k, h.2 k⟩, fun h => ⟨fun k => (h k).1, fun k => (h k).2⟩⟩

lemma isClosed_cube (m : ℕ) : IsClosed (cube m) := isClosed_Icc

lemma ae_mem_cube {m : ℕ} {F : Measure (Fin m → ℝ)} (hF : F (cube m)ᶜ = 0) :
    ∀ᵐ θ ∂F, θ ∈ cube m := by
  rw [ae_iff]; exact hF

lemma norm_le_one_of_mem_cube {m : ℕ} {θ : Fin m → ℝ} (h : θ ∈ cube m) : ‖θ‖ ≤ 1 := by
  rw [mem_cube_iff] at h
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun k => ?_
  rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [(h k).1, (h k).2]

lemma integrable_sig {E : Type*} [MeasurableSpace E] {K : ℕ} (F : Measure E) [IsFiniteMeasure F]
    (π : Scheme E K) (s : Fin K) : Integrable (π.sig s) F := by
  refine Integrable.of_bound (π.measurable_sig s).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun θ => ?_)
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [π.sig_nonneg s θ], sig_le_one π s θ⟩

lemma integrable_sig_smul {m K : ℕ} {F : Measure (Fin m → ℝ)} [IsFiniteMeasure F]
    (hF : F (cube m)ᶜ = 0) (π : Scheme (Fin m → ℝ) K) (s : Fin K) :
    Integrable (fun θ => π.sig s θ • θ) F := by
  refine Integrable.of_bound (((π.measurable_sig s).smul measurable_id).aestronglyMeasurable) 1
    ((ae_mem_cube hF).mono fun θ hθ => ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (π.sig_nonneg s θ)]
  calc π.sig s θ * ‖θ‖ ≤ 1 * 1 :=
        mul_le_mul (sig_le_one π s θ) (norm_le_one_of_mem_cube hθ) (norm_nonneg _) zero_le_one
    _ = 1 := by norm_num

lemma integrable_id_cube {m : ℕ} {F : Measure (Fin m → ℝ)} [IsFiniteMeasure F]
    (hF : F (cube m)ᶜ = 0) : Integrable (fun θ : Fin m → ℝ => θ) F := by
  refine Integrable.of_bound measurable_id.aestronglyMeasurable 1
    ((ae_mem_cube hF).mono fun θ hθ => norm_le_one_of_mem_cube hθ)

lemma integral_apply_coord {m : ℕ} {F : Measure (Fin m → ℝ)} {f : (Fin m → ℝ) → (Fin m → ℝ)}
    (hf : Integrable f F) (k : Fin m) : (∫ θ, f θ ∂F) k = ∫ θ, f θ k ∂F := by
  have := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) k).integral_comp_comm hf
  simpa using this.symm

lemma postMean_mem_cube {m K : ℕ} {F : Measure (Fin m → ℝ)} [IsFiniteMeasure F]
    (hF : F (cube m)ᶜ = 0) (ρ : Scheme (Fin m → ℝ) K) (s : Fin K) (hp : 0 < sigProb F ρ s) :
    postMean F ρ s ∈ cube m := by
  rw [mem_cube_iff]
  intro k
  have hint := integrable_sig_smul hF ρ s
  have hk : (postMean F ρ s) k = (sigProb F ρ s)⁻¹ * ∫ θ, ρ.sig s θ * θ k ∂F := by
    simp only [postMean, Pi.smul_apply, smul_eq_mul]
    rw [integral_apply_coord hint k]
    simp [smul_eq_mul]
  rw [hk]
  have hae := ae_mem_cube hF
  have h0 : 0 ≤ ∫ θ, ρ.sig s θ * θ k ∂F :=
    integral_nonneg_of_ae (hae.mono fun θ hθ =>
      mul_nonneg (ρ.sig_nonneg s θ) (((mem_cube_iff θ).1 hθ) k).1)
  have hI : Integrable (fun θ => ρ.sig s θ * θ k) F := by
    have := (integral_apply_coord hint k)
    have h2 : Integrable (fun θ => (ρ.sig s θ • θ) k) F :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) k).integrable_comp hint
    simpa using h2
  have h1 : ∫ θ, ρ.sig s θ * θ k ∂F ≤ sigProb F ρ s := by
    unfold sigProb
    refine integral_mono_ae hI (integrable_sig F ρ s) (hae.mono fun θ hθ => ?_)
    have := ((mem_cube_iff θ).1 hθ k).2
    calc ρ.sig s θ * θ k ≤ ρ.sig s θ * 1 := mul_le_mul_of_nonneg_left this (ρ.sig_nonneg s θ)
      _ = ρ.sig s θ := mul_one _
  constructor
  · exact mul_nonneg (inv_nonneg.2 hp.le) h0
  · rw [inv_mul_le_iff₀ hp]; simpa using h1

lemma sigProb_nonneg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]
    {K : ℕ} (F : Measure E) (π : Scheme E K) (s : Fin K) : 0 ≤ sigProb F π s :=
  integral_nonneg fun θ => π.sig_nonneg s θ

lemma term_nonneg {m K : ℕ} {F : Measure (Fin m → ℝ)} [IsFiniteMeasure F]
    (hF : F (cube m)ᶜ = 0) {u : (Fin m → ℝ) → ℝ} (hu : IsUtility (cube m) u)
    (ρ : Scheme (Fin m → ℝ) K) (s : Fin K) : 0 ≤ sigProb F ρ s * u (postMean F ρ s) := by
  rcases (sigProb_nonneg F ρ s).lt_or_eq with h | h
  · exact mul_nonneg h.le (hu.mem_Icc _ (postMean_mem_cube hF ρ s h)).1
  · rw [← h, zero_mul]

lemma frontier_null {m : ℕ} {F : Measure (Fin m → ℝ)} (hac : F ≪ volume) {P : Set (Fin m → ℝ)}
    (hP : Convex ℝ P) : F (frontier P) = 0 :=
  hac (Convex.addHaar_frontier volume hP)

lemma mem_of_mem_closure_not_frontier {m : ℕ} {P : Set (Fin m → ℝ)} {θ : Fin m → ℝ}
    (h1 : θ ∈ closure P) (h2 : θ ∉ frontier P) : θ ∈ P := by
  have : θ ∈ interior P := by
    by_contra h; exact h2 ⟨h1, h⟩
  exact interior_subset this

lemma linf {m : ℕ} (w : Fin m → ℝ) : IsLinearMap ℝ (fun θ : Fin m → ℝ => ∑ k, w k * θ k) :=
  ⟨fun x y => by simp [mul_add, Finset.sum_add_distrib],
   fun a x => by simp [Finset.mul_sum, mul_left_comm]⟩

lemma cont_linf {m : ℕ} (w : Fin m → ℝ) : Continuous (fun θ : Fin m → ℝ => ∑ k, w k * θ k) :=
  continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_apply k)

end ExplainInfoDesign.ConvAux

open ExplainInfoDesign ExplainInfoDesign.ConvAux

theorem solution (m : ℕ) (hm : 1 ≤ m) (F : Measure (Fin m → ℝ))
    (hF : IsContinuousPrior (cube m) F) (u : (Fin m → ℝ) → ℝ) (hu : IsUtility (cube m) u)
    (K : ℕ) (π : Scheme (Fin m → ℝ) K) (hπ : IsPooling (m + 1) (cube m) F π) :
    ∃ πc : Scheme (Fin m → ℝ) K, IsConvexPartitional (cube m) πc ∧
      expUtil F u π ≤ ((m : ℝ) + 1) * expUtil F u πc := by
  classical
  have hF' := hF
  obtain ⟨⟨hprob, hnull⟩, hac, hsupp⟩ := hF
  have := hprob
  obtain ⟨n, P, part, hPc, hPsub, hcov, hover, hsupp_s, hcard, hmean⟩ := hπ
  have hK : 0 < K := by
    rcases Nat.eq_zero_or_pos K with h | h
    · subst h; have := π.sum_sig 0; simp at this
    · exact h
  let s0 : Fin K := ⟨0, hK⟩
  obtain ⟨p, hp⟩ : ∃ p : Fin K → ℝ, p = fun s => sigProb F π s := ⟨_, rfl⟩
  obtain ⟨μ, hμ⟩ : ∃ μ : Fin K → (Fin m → ℝ), μ = fun s => postMean F π s := ⟨_, rfl⟩
  have hp0 : ∀ s, 0 ≤ p s := fun s => by rw [hp]; exact sigProb_nonneg F π s
  have hpdef : ∀ s, ∫ θ, π.sig s θ ∂F = p s := fun s => by rw [hp]; rfl
  obtain ⟨T, hT⟩ : ∃ T : Fin n → Finset (Fin K),
      T = fun i => Finset.univ.filter (fun s => part s = i ∧ 0 < p s) := ⟨_, rfl⟩
  have memT : ∀ i s, s ∈ T i ↔ part s = i ∧ 0 < p s := by intro i s; simp [hT]
  have hcardT : ∀ i, (T i).card ≤ m + 1 := by intro i; rw [hT, hp]; exact hcard i
  have hμP : ∀ s, 0 < p s → μ s ∈ P (part s) := fun s hs => by
    rw [hμ]; exact hmean s (by rw [hp] at hs; exact hs)
  have hμcube : ∀ s, 0 < p s → μ s ∈ cube m := fun s hs => hPsub _ (hμP s hs)
  have hu0 : ∀ s, 0 < p s → 0 ≤ u (μ s) := fun s hs => (hu.mem_Icc _ (hμcube s hs)).1
  have hsm : ∀ s, 0 < p s → (∫ θ, π.sig s θ • θ ∂F) = p s • μ s := by
    intro s hs
    have : μ s = (p s)⁻¹ • ∫ θ, π.sig s θ • θ ∂F := by rw [hμ, hp]; rfl
    rw [this, smul_inv_smul₀ hs.ne']
  have hzero : ∀ s, ∀ᵐ θ ∂F, p s = 0 → π.sig s θ = 0 := by
    intro s
    by_cases h : p s = 0
    · have h' : ∫ θ, π.sig s θ ∂F = 0 := by rw [hpdef]; exact h
      have := (integral_eq_zero_iff_of_nonneg (fun θ => π.sig_nonneg s θ)
        (integrable_sig F π s)).1 h'
      exact this.mono fun θ hθ _ => hθ
    · exact Filter.Eventually.of_forall fun θ h' => absurd h' h
  have hKEY : ∀ᵐ θ ∂F, θ ∈ cube m ∧ (∀ s, π.sig s θ ≠ 0 → 0 < p s ∧ θ ∈ P (part s)) ∧
      (∀ i j, i ≠ j → θ ∉ P i ∩ P j) ∧ (∀ i, θ ∉ frontier (P i)) := by
    have h1 := ae_mem_cube hnull
    have h2 : ∀ᵐ θ ∂F, ∀ s, (p s = 0 → π.sig s θ = 0) ∧ (θ ∉ P (part s) → π.sig s θ = 0) :=
      ae_all_iff.2 fun s => (hzero s).and (hsupp_s s)
    have h3 : ∀ᵐ θ ∂F, ∀ i j, i ≠ j → θ ∉ P i ∩ P j :=
      ae_all_iff.2 fun i => ae_all_iff.2 fun j => by
        by_cases hij : i = j
        · exact Filter.Eventually.of_forall fun θ h => absurd hij h
        · exact (measure_eq_zero_iff_ae_notMem.1 (hover i j hij)).mono fun θ hθ _ => hθ
    have h4 : ∀ᵐ θ ∂F, ∀ i, θ ∉ frontier (P i) :=
      ae_all_iff.2 fun i => measure_eq_zero_iff_ae_notMem.1 (frontier_null hac (hPc i))
    filter_upwards [h1, h2, h3, h4] with θ h1 h2 h3 h4
    refine ⟨h1, fun s hs => ⟨?_, ?_⟩, h3, h4⟩
    · rcases (hp0 s).lt_or_eq with h | h
      · exact h
      · exact absurd ((h2 s).1 h.symm) hs
    · by_contra h; exact hs ((h2 s).2 h)
  have ht : ∀ i, ∃ t : Fin K, (T i).Nonempty →
      t ∈ T i ∧ ∀ s ∈ T i, p s * u (μ s) ≤ p t * u (μ t) := by
    intro i
    by_cases h : (T i).Nonempty
    · obtain ⟨t, htm, hmax⟩ := Finset.exists_max_image (T i) (fun s => p s * u (μ s)) h
      exact ⟨t, fun _ => ⟨htm, hmax⟩⟩
    · exact ⟨s0, fun h' => absurd h' h⟩
  choose t ht using ht
  have ht' : ∀ i, ∃ t' : Fin K, 2 ≤ (T i).card → t' ∈ T i ∧ t' ≠ t i := by
    intro i
    by_cases h : 2 ≤ (T i).card
    · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (by omega : 1 < (T i).card)
      by_cases hat : a = t i
      · exact ⟨b, fun _ => ⟨hb, fun hbt => hab (hat.trans hbt.symm)⟩⟩
      · exact ⟨a, fun _ => ⟨ha, hat⟩⟩
    · exact ⟨s0, fun h' => absurd h' h⟩
  choose t' ht' using ht'
  have hpart_t : ∀ i, (T i).Nonempty → part (t i) = i ∧ 0 < p (t i) := fun i h =>
    (memT i (t i)).1 (ht i h).1
  have hsuppcl : ∀ s, ∀ᵐ θ ∂F, θ ∉ closure (P (part s)) → π.sig s θ = 0 :=
    fun s => (hsupp_s s).mono fun θ h hθ => h (fun h' => hθ (subset_closure h'))
  have hclsub : ∀ i, closure (P i) ⊆ cube m := fun i =>
    closure_minimal (hPsub i) (isClosed_cube m)
  have hint_cl : ∀ s, ∫ θ in closure (P (part s)), π.sig s θ ∂F = p s := by
    intro s; rw [setIntegral_eq_integral_of_ae_compl_eq_zero (hsuppcl s), hpdef]
  have hcent_cl : ∀ s, 0 < p s →
      ∫ θ in closure (P (part s)), π.sig s θ • (θ - μ s) ∂F = 0 := by
    intro s hs
    rw [setIntegral_eq_integral_of_ae_compl_eq_zero
      ((hsuppcl s).mono fun θ h hθ => by rw [h hθ, zero_smul])]
    have e1 : ∫ θ, π.sig s θ • (θ - μ s) ∂F =
        ∫ θ, π.sig s θ • θ ∂F - ∫ θ, π.sig s θ • μ s ∂F := by
      rw [← integral_sub (integrable_sig_smul hnull π s) ((integrable_sig F π s).smul_const _)]
      congr 1; funext θ; rw [smul_sub]
    rw [e1, integral_smul_const, hsm s hs, hpdef, sub_self]
  have hH : ∀ i, ∃ (w : Fin m → ℝ) (c : ℝ), 2 ≤ (T i).card →
      IsMaxCentroidHalfspace F (closure (P i)) (μ (t i)) w c ∧
        p (t i) ≤ F.real (closure (P i) ∩ halfspace w c) := by
    intro i
    by_cases h2 : 2 ≤ (T i).card
    · have hne : (T i).Nonempty := Finset.card_pos.1 (by omega)
      obtain ⟨hpart, hpos⟩ := hpart_t i hne
      have e := hint_cl (t i); rw [hpart] at e
      have e2 := hcent_cl (t i) hpos; rw [hpart] at e2
      have L := lemma_4_3 m hm F hF' (closure (P i)) (hPc i).closure (hclsub i)
        (π.sig (t i)) (π.measurable_sig _) (fun θ => ⟨π.sig_nonneg _ θ, sig_le_one π _ θ⟩)
        (by rw [e]; exact hpos) (μ (t i)) e2
      obtain ⟨w, c, hwc⟩ := L.1
      refine ⟨w, c, fun _ => ⟨hwc, ?_⟩⟩
      have := L.2 w c hwc
      rwa [e] at this
    · exact ⟨0, 0, fun h => absurd h h2⟩
  choose w c hwc using hH
  obtain ⟨Q, hQ⟩ : ∃ Q : Fin K → Set (Fin m → ℝ), Q = fun s =>
      if 0 < p s ∧ s = t (part s) ∧ 2 ≤ (T (part s)).card then
        closure (P (part s)) ∩ halfspace (w (part s)) (c (part s))
      else if 0 < p s ∧ s = t (part s) then closure (P (part s))
      else if 0 < p s ∧ 2 ≤ (T (part s)).card ∧ s = t' (part s) then
        closure (P (part s)) ∩ {θ | c (part s) < ∑ k, w (part s) k * θ k}
      else ∅ := ⟨_, rfl⟩
  have hQsub : ∀ s, Q s ⊆ closure (P (part s)) := by
    intro s θ hθ; rw [hQ] at hθ; dsimp only at hθ
    split_ifs at hθ
    · exact hθ.1
    · exact hθ
    · exact hθ.1
    · exact absurd hθ (notMem_empty θ)
  have hQspec : ∀ s θ, θ ∈ Q s → 0 < p s ∧
      ((s = t (part s) ∧ (2 ≤ (T (part s)).card → θ ∈ halfspace (w (part s)) (c (part s)))) ∨
        (2 ≤ (T (part s)).card ∧ s = t' (part s) ∧ c (part s) < ∑ k, w (part s) k * θ k)) := by
    intro s θ hθ; rw [hQ] at hθ; dsimp only at hθ
    split_ifs at hθ with h1 h2 h3
    · exact ⟨h1.1, Or.inl ⟨h1.2.1, fun _ => hθ.2⟩⟩
    · exact ⟨h2.1, Or.inl ⟨h2.2, fun h => absurd ⟨h2.1, h2.2, h⟩ h1⟩⟩
    · exact ⟨h3.1, Or.inr ⟨h3.2.1, h3.2.2, hθ.2⟩⟩
    · exact absurd hθ (notMem_empty θ)
  have hQt2 : ∀ i, 2 ≤ (T i).card → Q (t i) = closure (P i) ∩ halfspace (w i) (c i) := by
    intro i h2
    obtain ⟨hpart, hpos⟩ := hpart_t i (Finset.card_pos.1 (by omega))
    rw [hQ]; dsimp only; rw [hpart, if_pos ⟨hpos, hpart.symm ▸ rfl, h2⟩]
  have hQt1 : ∀ i, (T i).Nonempty → ¬ 2 ≤ (T i).card → Q (t i) = closure (P i) := by
    intro i hne h2
    obtain ⟨hpart, hpos⟩ := hpart_t i hne
    rw [hQ]; dsimp only; rw [hpart, if_neg (fun h => h2 h.2.2), if_pos ⟨hpos, hpart.symm ▸ rfl⟩]
  have hQt' : ∀ i, 2 ≤ (T i).card →
      Q (t' i) = closure (P i) ∩ {θ | c i < ∑ k, w i k * θ k} := by
    intro i h2
    obtain ⟨hmem, hne⟩ := ht' i h2
    obtain ⟨hpart, hpos⟩ := (memT i (t' i)).1 hmem
    rw [hQ]; dsimp only; rw [hpart, if_neg (fun h => hne h.2.1), if_neg (fun h => hne h.2),
      if_pos ⟨hpos, h2, hpart.symm ▸ rfl⟩]
  have hhalf_closed : ∀ (w' : Fin m → ℝ) (c' : ℝ), IsClosed (halfspace w' c') := fun w' c' =>
    isClosed_le (cont_linf w') continuous_const
  have hopen_half : ∀ (w' : Fin m → ℝ) (c' : ℝ), IsOpen {θ : Fin m → ℝ | c' < ∑ k, w' k * θ k} :=
    fun w' c' => isOpen_lt continuous_const (cont_linf w')
  have hQmeas : ∀ s, MeasurableSet (Q s) := by
    intro s; rw [hQ]; dsimp only
    split_ifs
    · exact isClosed_closure.measurableSet.inter (hhalf_closed _ _).measurableSet
    · exact isClosed_closure.measurableSet
    · exact isClosed_closure.measurableSet.inter (hopen_half _ _).measurableSet
    · exact MeasurableSet.empty
  have hQconv : ∀ s, Convex ℝ (Q s) := by
    intro s; rw [hQ]; dsimp only
    split_ifs
    · exact (hPc _).closure.inter (convex_halfSpace_le (linf _) _)
    · exact (hPc _).closure
    · exact (hPc _).closure.inter (convex_halfSpace_gt (linf _) _)
    · exact convex_empty
  have hQcube : ∀ s, Q s ⊆ cube m := fun s => (hQsub s).trans (hclsub _)
  have hclover : ∀ i j, i ≠ j → F (closure (P i) ∩ closure (P j)) = 0 := by
    intro i j hij
    apply measure_eq_zero_iff_ae_notMem.2
    filter_upwards [hKEY] with θ hθ
    rintro ⟨h1, h2⟩
    exact hθ.2.2.1 i j hij ⟨mem_of_mem_closure_not_frontier h1 (hθ.2.2.2 i),
      mem_of_mem_closure_not_frontier h2 (hθ.2.2.2 j)⟩
  have hQover : ∀ s s', s ≠ s' → F (Q s ∩ Q s') = 0 := by
    intro s s' hss
    by_cases hpp : part s = part s'
    · have : Q s ∩ Q s' = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        rintro θ ⟨h1, h2⟩
        obtain ⟨-, h1⟩ := hQspec s θ h1
        obtain ⟨-, h2⟩ := hQspec s' θ h2
        rw [← hpp] at h2
        rcases h1 with ⟨e1, f1⟩ | ⟨g1, e1, f1⟩ <;> rcases h2 with ⟨e2, f2⟩ | ⟨g2, e2, f2⟩
        · exact hss (e1.trans e2.symm)
        · have := f1 g2; simp only [halfspace, mem_setOf_eq] at this; linarith
        · have := f2 g1; simp only [halfspace, mem_setOf_eq] at this; linarith
        · exact hss (e1.trans e2.symm)
      rw [this, measure_empty]
    · exact measure_mono_null (inter_subset_inter (hQsub s) (hQsub s')) (hclover _ _ hpp)
  obtain ⟨U, hU⟩ : ∃ U : Set (Fin m → ℝ),
      U = ⋃ i, (if (T i).Nonempty then closure (P i) else ∅) := ⟨_, rfl⟩
  have hUclosed : IsClosed U := by
    rw [hU]; refine isClosed_iUnion_of_finite fun i => ?_
    split_ifs
    · exact isClosed_closure
    · exact isClosed_empty
  have hUnull : F Uᶜ = 0 := by
    apply measure_eq_zero_iff_ae_notMem.2
    filter_upwards [hKEY] with θ hθ
    intro hU'
    apply hU'
    obtain ⟨s, hs⟩ : ∃ s, π.sig s θ ≠ 0 := by
      by_contra h; push_neg at h
      have := π.sum_sig θ; simp [h] at this
    obtain ⟨hps, hPs⟩ := hθ.2.1 s hs
    rw [hU]; refine mem_iUnion.2 ⟨part s, ?_⟩
    rw [if_pos ⟨s, (memT _ s).2 ⟨rfl, hps⟩⟩]
    exact subset_closure hPs
  have hcubeU : cube m ⊆ U := by
    intro θ hθ
    by_contra hθU
    have := hsupp Uᶜ hUclosed.isOpen_compl ⟨θ, hθU, hθ⟩
    rw [hUnull] at this; exact lt_irrefl _ this
  have hcover : cube m ⊆ ⋃ s, Q s := by
    intro θ hθ
    have := hcubeU hθ
    rw [hU, mem_iUnion] at this
    obtain ⟨i, hi⟩ := this
    split_ifs at hi with hne
    · by_cases h2 : 2 ≤ (T i).card
      · by_cases hh : θ ∈ halfspace (w i) (c i)
        · exact mem_iUnion.2 ⟨t i, by rw [hQt2 i h2]; exact ⟨hi, hh⟩⟩
        · refine mem_iUnion.2 ⟨t' i, ?_⟩
          rw [hQt' i h2]; refine ⟨hi, ?_⟩
          simp only [halfspace, mem_setOf_eq, not_le] at hh; exact hh
      · exact mem_iUnion.2 ⟨t i, by rw [hQt1 i hne h2]; exact hi⟩
    · exact absurd hi (notMem_empty θ)
  have hint_disj : ∀ s s', s ≠ s' → Disjoint (interior (Q s)) (interior (Q s')) := by
    intro s s' hss
    rw [Set.disjoint_iff_inter_eq_empty]
    by_contra hne
    obtain ⟨θ, hθ⟩ := nonempty_iff_ne_empty.2 hne
    have hpos := hsupp _ (isOpen_interior.inter isOpen_interior)
      ⟨θ, hθ, hQcube s (interior_subset hθ.1)⟩
    have : F (interior (Q s) ∩ interior (Q s')) = 0 :=
      measure_mono_null (inter_subset_inter interior_subset interior_subset) (hQover s s' hss)
    rw [this] at hpos; exact lt_irrefl _ hpos
  obtain ⟨R, hR⟩ : ∃ R : Fin K → Set (Fin m → ℝ),
      R = fun s => Q s ∪ (if s = s0 then (⋃ j, Q j)ᶜ else ∅) := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : Set (Fin m → ℝ), A = ⋃ j, interior (Q j) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : Fin K → Set (Fin m → ℝ),
      D = fun s => interior (Q s) ∪ (disjointed R s \ A) := ⟨_, rfl⟩
  have hRmeas : ∀ s, MeasurableSet (R s) := by
    intro s; rw [hR]; dsimp only
    refine (hQmeas s).union ?_
    split_ifs
    · exact (MeasurableSet.iUnion hQmeas).compl
    · exact MeasurableSet.empty
  have hAmeas : MeasurableSet A := by
    rw [hA]; exact MeasurableSet.iUnion fun j => isOpen_interior.measurableSet
  have hDmeas : ∀ s, MeasurableSet (D s) := by
    intro s; rw [hD]; dsimp only
    refine isOpen_interior.measurableSet.union (MeasurableSet.diff ?_ hAmeas)
    rw [disjointed_eq_inter_compl]
    exact (hRmeas s).inter (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      (hRmeas j).compl)
  have hDdisj : ∀ s s' θ, θ ∈ D s → θ ∈ D s' → s = s' := by
    intro s s' θ h1 h2
    by_contra hss
    rw [hD] at h1 h2; dsimp only at h1 h2
    rcases h1 with h1 | ⟨h1, h1A⟩ <;> rcases h2 with h2 | ⟨h2, h2A⟩
    · exact Set.disjoint_left.1 (hint_disj s s' hss) h1 h2
    · exact h2A (by rw [hA]; exact mem_iUnion.2 ⟨s, h1⟩)
    · exact h1A (by rw [hA]; exact mem_iUnion.2 ⟨s', h2⟩)
    · exact Set.disjoint_left.1 (disjoint_disjointed R hss) h1 h2
  have hDcover : ∀ θ, ∃ s, θ ∈ D s := by
    intro θ
    by_cases hθA : θ ∈ A
    · rw [hA, mem_iUnion] at hθA
      obtain ⟨j, hj⟩ := hθA
      exact ⟨j, by rw [hD]; exact Or.inl hj⟩
    · have : θ ∈ ⋃ j, R j := by
        by_cases hq : θ ∈ ⋃ j, Q j
        · obtain ⟨j, hj⟩ := mem_iUnion.1 hq
          exact mem_iUnion.2 ⟨j, by rw [hR]; exact Or.inl hj⟩
        · exact mem_iUnion.2 ⟨s0, by rw [hR]; dsimp only; rw [if_pos rfl]; exact Or.inr hq⟩
      rw [← iUnion_disjointed] at this
      obtain ⟨j, hj⟩ := mem_iUnion.1 this
      exact ⟨j, by rw [hD]; exact Or.inr ⟨hj, hθA⟩⟩
  have hDQ : ∀ s θ, θ ∈ ⋃ j, Q j → θ ∈ D s → θ ∈ Q s := by
    intro s θ hq h
    rw [hD] at h; dsimp only at h
    rcases h with h | ⟨h, -⟩
    · exact interior_subset h
    · have := disjointed_subset R s h
      rw [hR] at this; dsimp only at this
      rcases this with h' | h'
      · exact h'
      · split_ifs at h'
        · exact absurd hq h'
        · exact absurd h' (notMem_empty θ)
  have hintD : ∀ s, interior (Q s) ⊆ D s := fun s θ h => by rw [hD]; exact Or.inl h
  have hgood : ∀ᵐ θ ∂F, θ ∈ ⋃ j, Q j ∧ ∀ j k, θ ∈ Q j → θ ∈ Q k → j = k := by
    have h1 : ∀ᵐ θ ∂F, θ ∈ ⋃ j, Q j := (ae_mem_cube hnull).mono fun θ h => hcover h
    have h2 : ∀ᵐ θ ∂F, ∀ j k, θ ∈ Q j → θ ∈ Q k → j = k :=
      ae_all_iff.2 fun j => ae_all_iff.2 fun k => by
        by_cases hjk : j = k
        · exact Filter.Eventually.of_forall fun _ _ _ => hjk
        · exact (measure_eq_zero_iff_ae_notMem.1 (hQover j k hjk)).mono
            fun θ hθ h1 h2 => absurd ⟨h1, h2⟩ hθ
    exact h1.and h2
  have hDQae : ∀ s, ∀ᵐ θ ∂F, (θ ∈ D s ↔ θ ∈ Q s) := by
    intro s
    filter_upwards [hgood] with θ ⟨hq, huniq⟩
    refine ⟨hDQ s θ hq, fun hθ => ?_⟩
    by_cases hi : θ ∈ interior (Q s)
    · exact hintD s hi
    · rw [hD]; refine Or.inr ⟨?_, ?_⟩
      · rw [disjointed_eq_inter_compl]
        refine ⟨by rw [hR]; exact Or.inl hθ, mem_iInter.2 fun j => mem_iInter.2 fun hj => ?_⟩
        rw [hR]; dsimp only
        rintro (h | h)
        · exact (ne_of_lt hj) (huniq j s h hθ)
        · split_ifs at h
          · exact h hq
          · exact notMem_empty θ h
      · rw [hA]; intro h
        obtain ⟨j, hj⟩ := mem_iUnion.1 h
        have := huniq j s (interior_subset hj) hθ
        subst this; exact hi hj
  let πc : Scheme (Fin m → ℝ) K :=
    { sig := fun s => (D s).indicator 1
      measurable_sig := fun s => measurable_one.indicator (hDmeas s)
      sig_nonneg := fun s θ => Set.indicator_nonneg (fun _ _ => zero_le_one) θ
      sum_sig := fun θ => by
        obtain ⟨s, hs⟩ := hDcover θ
        rw [Finset.sum_eq_single s]
        · rw [indicator_of_mem hs]; rfl
        · intro b _ hb
          exact indicator_of_notMem (fun h => hb (hDdisj b s θ h hs)) _
        · intro h; exact absurd (Finset.mem_univ s) h }
  have hπc_part : IsConvexPartitional (cube m) πc := by
    refine ⟨Q, hQconv, hQcube, hcover, hint_disj, ?_, ?_⟩
    · intro s θ hθ hne
      have : θ ∈ D s := by
        by_contra h; exact hne (indicator_of_notMem h _)
      exact hDQ s θ (hcover hθ) this
    · intro s θ _ hθ
      show (D s).indicator 1 θ = 1
      rw [indicator_of_mem (hintD s hθ)]; rfl
  refine ⟨πc, hπc_part, ?_⟩
  have hsigc_ae : ∀ s, ∀ᵐ θ ∂F, πc.sig s θ = (Q s).indicator 1 θ := by
    intro s
    filter_upwards [hDQae s] with θ h
    show (D s).indicator 1 θ = (Q s).indicator 1 θ
    by_cases hq : θ ∈ Q s
    · rw [indicator_of_mem (h.2 hq), indicator_of_mem hq]
    · rw [indicator_of_notMem (mt h.1 hq), indicator_of_notMem hq]
  have hsigProbc : ∀ s, sigProb F πc s = F.real (Q s) := by
    intro s
    show ∫ θ, πc.sig s θ ∂F = _
    rw [integral_congr_ae (hsigc_ae s), integral_indicator_one (hQmeas s)]
  have hmomc : ∀ s, ∫ θ, πc.sig s θ • θ ∂F = ∫ θ in Q s, θ ∂F := by
    intro s
    rw [← integral_indicator (hQmeas s)]
    refine integral_congr_ae ((hsigc_ae s).mono fun θ h => ?_)
    show πc.sig s θ • θ = (Q s).indicator (fun θ => θ) θ
    rw [h]
    by_cases hq : θ ∈ Q s
    · rw [indicator_of_mem hq, indicator_of_mem hq]; simp
    · rw [indicator_of_notMem hq, indicator_of_notMem hq, zero_smul]
  have hpm : ∀ (ρ : Scheme (Fin m → ℝ) K) s,
      postMean F ρ s = (sigProb F ρ s)⁻¹ • ∫ θ, ρ.sig s θ • θ ∂F := fun _ _ => rfl
  have hgi : ∀ i, (T i).Nonempty →
      p (t i) * u (μ (t i)) ≤ sigProb F πc (t i) * u (postMean F πc (t i)) := by
    intro i hne
    obtain ⟨hpart, hpos⟩ := hpart_t i hne
    by_cases h2 : 2 ≤ (T i).card
    · obtain ⟨⟨⟨hposQ, hcent⟩, -⟩, hle⟩ := hwc i h2
      rw [← hQt2 i h2] at hposQ hcent hle
      have hint : ∫ θ in Q (t i), θ ∂F = F.real (Q (t i)) • μ (t i) := by
        rw [integral_sub (integrable_id_cube hnull).integrableOn (integrableOn_const ?_),
          setIntegral_const, sub_eq_zero] at hcent
        · exact hcent
        · exact measure_ne_top _ _
      have hpmc : postMean F πc (t i) = μ (t i) := by
        rw [hpm, hmomc, hint, hsigProbc, inv_smul_smul₀ hposQ.ne']
      rw [hpmc, hsigProbc]
      exact mul_le_mul_of_nonneg_right hle (hu0 _ hpos)
    · have hQe := hQt1 i hne h2
      have hae : ∀ᵐ θ ∂F, πc.sig (t i) θ = π.sig (t i) θ := by
        filter_upwards [hsigc_ae (t i), hKEY] with θ h1 hθ
        rw [h1, hQe]
        by_cases hcl : θ ∈ closure (P i)
        · rw [indicator_of_mem hcl]
          have hPi : θ ∈ P i := mem_of_mem_closure_not_frontier hcl (hθ.2.2.2 i)
          have hothers : ∀ s', s' ≠ t i → π.sig s' θ = 0 := by
            intro s' hs'
            by_contra hne'
            obtain ⟨hps', hPs'⟩ := hθ.2.1 s' hne'
            have hpi : part s' = i := by
              by_contra hpi
              exact hθ.2.2.1 _ _ hpi ⟨hPs', hPi⟩
            have hmem : s' ∈ T i := (memT i s').2 ⟨hpi, hps'⟩
            exact hs' (Finset.card_le_one.1 (by omega) s' hmem (t i) (ht i hne).1)
          have := π.sum_sig θ
          rw [Finset.sum_eq_single (t i) (fun b _ hb => hothers b hb)
            (fun h => absurd (Finset.mem_univ _) h)] at this
          rw [this]; rfl
        · rw [indicator_of_notMem hcl]
          by_contra hne'
          have := (hθ.2.1 (t i) (Ne.symm hne')).2
          rw [hpart] at this
          exact hcl (subset_closure this)
      have e1 : sigProb F πc (t i) = p (t i) := by
        rw [← hpdef]; exact integral_congr_ae hae
      have e2 : postMean F πc (t i) = μ (t i) := by
        rw [hμ]; show _ = postMean F π (t i)
        rw [hpm, hpm, e1, ← hpdef (t i)]
        exact congrArg₂ (fun a b => a • b) rfl
          (integral_congr_ae (hae.mono fun θ h => by simp only [h]))
      rw [e1, e2]
  have hgnn : ∀ i, (T i).Nonempty → 0 ≤ p (t i) * u (μ (t i)) := fun i hne =>
    mul_nonneg (hp0 _) (hu0 _ (hpart_t i hne).2)
  have hexp : expUtil F u π = ∑ s, p s * u (μ s) := by rw [hp, hμ]; rfl
  have hexpc : expUtil F u πc = ∑ s, sigProb F πc s * u (postMean F πc s) := rfl
  have step2 : ∑ s, p s * u (μ s) ≤
      ∑ s, (if 0 < p s then p (t (part s)) * u (μ (t (part s))) else 0) := by
    refine Finset.sum_le_sum fun s _ => ?_
    split_ifs with h
    · have hmem : s ∈ T (part s) := (memT _ s).2 ⟨rfl, h⟩
      exact (ht (part s) ⟨s, hmem⟩).2 s hmem
    · rw [le_antisymm (not_lt.1 h) (hp0 s), zero_mul]
  have step3 : ∑ s, (if 0 < p s then p (t (part s)) * u (μ (t (part s))) else 0) =
      ∑ i, ((T i).card : ℝ) * (p (t i) * u (μ (t i))) := by
    have : ∀ i, ((T i).card : ℝ) * (p (t i) * u (μ (t i))) =
        ∑ s, (if part s = i ∧ 0 < p s then p (t i) * u (μ (t i)) else 0) := by
      intro i
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hT]
    simp_rw [this]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases h : 0 < p s
    · simp [h]
    · simp [h]
  have step4 : ∑ i, ((T i).card : ℝ) * (p (t i) * u (μ (t i))) ≤
      ∑ i, ((m : ℝ) + 1) * (if (T i).Nonempty then p (t i) * u (μ (t i)) else 0) := by
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs with hne
    · have : ((T i).card : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast hcardT i
      exact mul_le_mul_of_nonneg_right this (hgnn i hne)
    · rw [Finset.not_nonempty_iff_eq_empty.1 hne]; simp
  have step6 : ∑ i, (if (T i).Nonempty then p (t i) * u (μ (t i)) else 0) ≤
      ∑ s, sigProb F πc s * u (postMean F πc s) := by
    calc ∑ i, (if (T i).Nonempty then p (t i) * u (μ (t i)) else 0)
        ≤ ∑ i, (if (T i).Nonempty then
            sigProb F πc (t i) * u (postMean F πc (t i)) else 0) := by
          refine Finset.sum_le_sum fun i _ => ?_
          split_ifs with hne
          · exact hgi i hne
          · exact le_rfl
      _ = ∑ i ∈ Finset.univ.filter (fun i => (T i).Nonempty),
            sigProb F πc (t i) * u (postMean F πc (t i)) := by rw [Finset.sum_filter]
      _ = ∑ s ∈ (Finset.univ.filter (fun i => (T i).Nonempty)).image t,
            sigProb F πc s * u (postMean F πc s) := by
          rw [Finset.sum_image]
          intro i hi j hj hij
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, mem_setOf_eq] at hi hj
          rw [← (hpart_t i hi).1, ← (hpart_t j hj).1, hij]
      _ ≤ ∑ s, sigProb F πc s * u (postMean F πc s) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun s _ _ => term_nonneg hnull hu πc s)
  rw [hexp, hexpc]
  calc ∑ s, p s * u (μ s)
      ≤ ∑ i, ((m : ℝ) + 1) * (if (T i).Nonempty then p (t i) * u (μ (t i)) else 0) :=
        step2.trans (step3.le.trans step4)
    _ = ((m : ℝ) + 1) * ∑ i, (if (T i).Nonempty then p (t i) * u (μ (t i)) else 0) := by
        rw [Finset.mul_sum]
    _ ≤ ((m : ℝ) + 1) * ∑ s, sigProb F πc s * u (postMean F πc s) :=
        mul_le_mul_of_nonneg_left step6 (by positivity)
