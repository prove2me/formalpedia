-- Prove2me | solution 1 for FoundationsML.MultiClass.gaussian_complexity_finite_subfamily_sup_eq_expected_sup
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T17:50:57.195265+00:00
-- url     : https://prove2.me/submissions/f4fcb2aa-1918-4d29-b1e0-ccf7e6600cff

import Mathlib

open MeasureTheory ProbabilityTheory Finset
open scoped Pointwise

namespace GFinAux

noncomputable abbrev γn (n : ℕ) : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n => gaussianReal 0 1

lemma coord_integrable (n : ℕ) (i : Fin n) : Integrable (fun g : Fin n → ℝ => g i) (γn n) :=
  ((memLp_id_gaussianReal 1).comp_measurePreserving (measurePreserving_eval _ i)).integrable le_rfl

/-- the single-function Gaussian statistic -/
noncomputable def W (n : ℕ) (g v : Fin n → ℝ) : ℝ := |(1 / (n : ℝ)) * ∑ i, g i * v i|

noncomputable def G (n : ℕ) (V : Set (Fin n → ℝ)) (g : Fin n → ℝ) : ℝ := ⨆ v : V, W n g v

lemma W_nonneg (n : ℕ) (g v : Fin n → ℝ) : 0 ≤ W n g v := abs_nonneg _

lemma W_le (n : ℕ) (g v : Fin n → ℝ) : W n g v ≤ (1 / (n : ℝ)) * ‖v‖ * ∑ i, |g i| := by
  unfold W
  rw [abs_mul, abs_of_nonneg (by positivity), mul_assoc]
  gcongr
  calc |∑ i, g i * v i| ≤ ∑ i, |g i * v i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ‖v‖ * |g i| := by
        gcongr with i; rw [abs_mul, mul_comm]; gcongr
        exact (Real.norm_eq_abs (v i)).symm ▸ norm_le_pi_norm v i
    _ = ‖v‖ * ∑ i, |g i| := by rw [mul_sum]

lemma W_sub (n : ℕ) (g g' v : Fin n → ℝ) :
    W n g v ≤ W n g' v + (1 / (n : ℝ)) * ‖v‖ * ∑ i, |g i - g' i| := by
  have : W n g v ≤ W n g' v + W n (g - g') v := by
    unfold W
    calc |(1 / (n : ℝ)) * ∑ i, g i * v i|
        = |(1 / (n : ℝ)) * ∑ i, g' i * v i + (1 / (n : ℝ)) * ∑ i, (g - g') i * v i| := by
          congr 1; rw [← mul_add, ← sum_add_distrib]; congr 1; apply sum_congr rfl; intro i _
          simp only [Pi.sub_apply]; ring
      _ ≤ _ := abs_add_le _ _
  refine this.trans ?_
  have h2 := W_le n (g - g') v
  simp only [Pi.sub_apply] at h2
  linarith

lemma W_neg (n : ℕ) (g v : Fin n → ℝ) : W n g (-v) = W n g v := by
  unfold W; rw [← abs_neg]; congr 1; simp [mul_neg, sum_neg_distrib]

lemma W_zero (n : ℕ) (g : Fin n → ℝ) : W n g 0 = 0 := by simp [W]

lemma W_smul (n : ℕ) (g v : Fin n → ℝ) {a : ℝ} (ha : 0 ≤ a) : W n g (a • v) = a * W n g v := by
  unfold W
  rw [← abs_of_nonneg ha, ← abs_mul, abs_of_nonneg ha]; congr 1
  simp only [Pi.smul_apply, smul_eq_mul, mul_sum]; apply sum_congr rfl; intro i _; ring

lemma W_convex (n : ℕ) (g : Fin n → ℝ) : ConvexOn ℝ Set.univ (W n g) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ => ?_⟩
  unfold W
  have e : (1 / (n : ℝ)) * ∑ i, g i * (a • x + b • y) i =
      a * ((1 / (n : ℝ)) * ∑ i, g i * x i) + b * ((1 / (n : ℝ)) * ∑ i, g i * y i) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl; intro i _; ring
  rw [e, smul_eq_mul, smul_eq_mul]
  calc |a * ((1 / (n : ℝ)) * ∑ i, g i * x i) + b * ((1 / (n : ℝ)) * ∑ i, g i * y i)|
      ≤ |a * ((1 / (n : ℝ)) * ∑ i, g i * x i)| + |b * ((1 / (n : ℝ)) * ∑ i, g i * y i)| :=
        abs_add_le _ _
    _ = _ := by rw [abs_mul a, abs_mul b, abs_of_nonneg ha, abs_of_nonneg hb]

lemma bound_of_bounded {n : ℕ} {V : Set (Fin n → ℝ)} (hV : Bornology.IsBounded V) :
    ∃ R, 0 ≤ R ∧ ∀ v ∈ V, ‖v‖ ≤ R := by
  obtain ⟨R, hR⟩ := hV.exists_norm_le
  exact ⟨max R 0, le_max_right _ _, fun v hv => (hR v hv).trans (le_max_left _ _)⟩

lemma bdd {n : ℕ} {V : Set (Fin n → ℝ)} (hV : Bornology.IsBounded V) (g : Fin n → ℝ) :
    BddAbove (Set.range fun v : V => W n g v) := by
  obtain ⟨R, hR0, hR⟩ := bound_of_bounded hV
  refine ⟨(1 / (n : ℝ)) * R * ∑ i, |g i|, ?_⟩
  rintro _ ⟨v, rfl⟩
  exact (W_le n g v).trans (by gcongr; exact hR v v.2)

lemma G_nonneg (n : ℕ) (V : Set (Fin n → ℝ)) (g : Fin n → ℝ) : 0 ≤ G n V g :=
  Real.iSup_nonneg fun v => W_nonneg n g v

lemma le_G {n : ℕ} {V : Set (Fin n → ℝ)} (hV : Bornology.IsBounded V) (g : Fin n → ℝ)
    {v : Fin n → ℝ} (hv : v ∈ V) : W n g v ≤ G n V g :=
  le_ciSup (f := fun v : V => W n g v) (bdd hV g) ⟨v, hv⟩

lemma G_le {n : ℕ} {V : Set (Fin n → ℝ)} (g : Fin n → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ v ∈ V, W n g v ≤ c) : G n V g ≤ c := by
  rcases V.eq_empty_or_nonempty with rfl | hne
  · unfold G
    haveI : IsEmpty (∅ : Set (Fin n → ℝ)) := Set.isEmpty_coe_sort.2 rfl
    rw [Real.iSup_of_isEmpty]; exact hc
  · haveI : Nonempty V := hne.to_subtype
    exact ciSup_le fun v => h v v.2

lemma G_mono {n : ℕ} {V V' : Set (Fin n → ℝ)} (hV' : Bornology.IsBounded V') (hsub : V ⊆ V')
    (g : Fin n → ℝ) : G n V g ≤ G n V' g :=
  G_le g (G_nonneg n V' g) fun v hv => le_G hV' g (hsub hv)

lemma G_bound {n : ℕ} {V : Set (Fin n → ℝ)} {R : ℝ} (hR0 : 0 ≤ R) (hR : ∀ v ∈ V, ‖v‖ ≤ R)
    (g : Fin n → ℝ) : G n V g ≤ (1 / (n : ℝ)) * R * ∑ i, |g i| :=
  G_le g (by positivity) fun v hv => (W_le n g v).trans (by gcongr; exact hR v hv)

lemma G_lip {n : ℕ} {V : Set (Fin n → ℝ)} (hV : Bornology.IsBounded V) :
    ∃ R, 0 ≤ R ∧ ∀ g g' : Fin n → ℝ, G n V g ≤ G n V g' + (1 / (n : ℝ)) * R * ∑ i, |g i - g' i| := by
  obtain ⟨R, hR0, hR⟩ := bound_of_bounded hV
  refine ⟨R, hR0, fun g g' => ?_⟩
  refine G_le g (by have := G_nonneg n V g'; positivity) fun v hv => ?_
  refine (W_sub n g g' v).trans ?_
  have h1 := le_G hV g' hv
  have h2 : (1 / (n : ℝ)) * ‖v‖ * ∑ i, |g i - g' i| ≤ (1 / (n : ℝ)) * R * ∑ i, |g i - g' i| := by
    gcongr; exact hR v hv
  linarith

lemma G_continuous {n : ℕ} {V : Set (Fin n → ℝ)} (hV : Bornology.IsBounded V) :
    Continuous (G n V) := by
  obtain ⟨R, hR0, h⟩ := G_lip hV
  refine (LipschitzWith.of_le_add_mul' R fun g g' => (h g g').trans ?_).continuous
  have hs : ∑ i, |g i - g' i| ≤ n * dist g g' := by
    calc ∑ i, |g i - g' i| ≤ ∑ _i : Fin n, dist g g' := by
          gcongr with i; rw [← Real.dist_eq]; exact dist_le_pi_dist g g' i
      _ = n * dist g g' := by simp
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [G_nonneg, dist_nonneg, hR0]
    exact mul_nonneg hR0 dist_nonneg
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have : (1 / (n : ℝ)) * R * ∑ i, |g i - g' i| ≤ R * dist g g' := by
      calc (1 / (n : ℝ)) * R * ∑ i, |g i - g' i| ≤ (1 / (n : ℝ)) * R * (n * dist g g') := by gcongr
        _ = R * dist g g' := by field_simp
    linarith

lemma G_integrable {n : ℕ} {V : Set (Fin n → ℝ)} (hV : Bornology.IsBounded V) :
    Integrable (G n V) (γn n) := by
  obtain ⟨R, hR0, hR⟩ := bound_of_bounded hV
  refine Integrable.mono' ((integrable_finsetSum univ fun i _ => (coord_integrable n i).abs).const_mul
    ((1 / (n : ℝ)) * R)) (G_continuous hV).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun g => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (G_nonneg n V g)]
  exact G_bound hR0 hR g

lemma G_union {n : ℕ} {V V' : Set (Fin n → ℝ)} (hV : Bornology.IsBounded V)
    (hV' : Bornology.IsBounded V') (g : Fin n → ℝ) : G n (V ∪ V') g ≤ G n V g + G n V' g := by
  refine G_le g (add_nonneg (G_nonneg _ _ _) (G_nonneg _ _ _)) fun v hv => ?_
  rcases hv with hv | hv
  · have := le_G hV g hv; have := G_nonneg n V' g; linarith
  · have := le_G hV' g hv; have := G_nonneg n V g; linarith

lemma G_smul {n : ℕ} {V : Set (Fin n → ℝ)} (hV : Bornology.IsBounded V) {a : ℝ} (ha : 0 ≤ a)
    (g : Fin n → ℝ) : G n (a • V) g = a * G n V g := by
  have hV' : Bornology.IsBounded (a • V) := hV.smul₀ a
  apply le_antisymm
  · refine G_le g (mul_nonneg ha (G_nonneg _ _ _)) ?_
    rintro _ ⟨v, hv, rfl⟩
    rw [W_smul n g v ha]; exact mul_le_mul_of_nonneg_left (le_G hV g hv) ha
  · rcases ha.eq_or_lt with rfl | ha'
    · simp [G_nonneg]
    · rw [← le_div_iff₀' ha']
      refine G_le g (div_nonneg (G_nonneg _ _ _) ha'.le) fun v hv => ?_
      rw [le_div_iff₀' ha', ← W_smul n g v ha]
      exact le_G hV' g (Set.smul_mem_smul_set hv)

lemma G_hull {n : ℕ} {V : Set (Fin n → ℝ)} (hV : Bornology.IsBounded V) (g : Fin n → ℝ) :
    G n (convexHull ℝ (V ∪ -V ∪ {0})) g = G n V g := by
  have hb : Bornology.IsBounded (V ∪ -V ∪ {0}) :=
    (hV.union hV.neg).union Bornology.isBounded_singleton
  have hhull : Bornology.IsBounded (convexHull ℝ (V ∪ -V ∪ {0})) := isBounded_convexHull.2 hb
  apply le_antisymm
  · refine G_le g (G_nonneg _ _ _) fun w hw => ?_
    have hconv : Convex ℝ {w : Fin n → ℝ | W n g w ≤ G n V g} := by
      simpa using (W_convex n g).convex_le (G n V g)
    have hsub : V ∪ -V ∪ {0} ⊆ {w : Fin n → ℝ | W n g w ≤ G n V g} := by
      rintro v ((hv | hv) | hv)
      · exact le_G hV g hv
      · show W n g v ≤ G n V g
        rw [← neg_neg v, W_neg]; exact le_G hV g hv
      · rw [Set.mem_singleton_iff] at hv; subst hv
        show W n g 0 ≤ G n V g
        rw [W_zero]; exact G_nonneg _ _ _
    exact convexHull_min hsub hconv hw
  · exact G_mono hhull (fun v hv => subset_convexHull ℝ _ (Or.inl (Or.inl hv))) g

lemma W_continuous (n : ℕ) (g : Fin n → ℝ) : Continuous (fun v : Fin n → ℝ => W n g v) := by
  unfold W; fun_prop

end GFinAux

open GFinAux in
theorem solution (n : ℕ) (hn : 0 < n) (V : Set (Fin n → ℝ)) (hV : Bornology.IsBounded V) :
    (⨆ (s : Finset (Fin n → ℝ)) (_ : ↑s ⊆ V),
        ∫⁻ g, s.sup (fun h => ENNReal.ofReal |(1 / (n : ℝ)) * ∑ i, g i * h i|)
          ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1)) =
      ENNReal.ofReal (∫ g, (⨆ v : V, |(1 / (n : ℝ)) * ∑ i, g i * (v : Fin n → ℝ) i|)
          ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1)) := by
  change (⨆ (s : Finset (Fin n → ℝ)) (_ : ↑s ⊆ V), ∫⁻ g, s.sup (fun h => ENNReal.ofReal (W n g h)) ∂(γn n))
    = ENNReal.ofReal (∫ g, G n V g ∂(γn n))
  have hGI := G_integrable hV
  have hofr : ENNReal.ofReal (∫ g, G n V g ∂(γn n)) = ∫⁻ g, ENNReal.ofReal (G n V g) ∂(γn n) :=
    ofReal_integral_eq_lintegral_ofReal hGI (Filter.Eventually.of_forall fun g => G_nonneg n V g)
  apply le_antisymm
  · refine iSup₂_le fun s hs => ?_
    rw [hofr]
    refine lintegral_mono fun g => Finset.sup_le fun h hh => ?_
    exact ENNReal.ofReal_le_ofReal (le_G hV g (hs hh))
  · rcases V.eq_empty_or_nonempty with rfl | hne
    · have : ∀ g, G n (∅ : Set (Fin n → ℝ)) g = 0 := fun g => by
        unfold G
        haveI : IsEmpty (∅ : Set (Fin n → ℝ)) := Set.isEmpty_coe_sort.2 rfl
        exact Real.iSup_of_isEmpty _
      simp [this]
    haveI : Nonempty V := hne.to_subtype
    obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq V
    obtain ⟨R, hR0, hR⟩ := bound_of_bounded hV
    let c : ℕ → (Fin n → ℝ) → ℝ := fun k g =>
      (Finset.range (k + 1)).sup' nonempty_range_add_one (fun m => W n g (u m))
    have hcG : ∀ k g, c k g ≤ G n V g := fun k g =>
      Finset.sup'_le _ _ fun m _ => le_G hV g (u m).2
    have hc0 : ∀ k g, 0 ≤ c k g := fun k g =>
      (W_nonneg n g _).trans (Finset.le_sup' (fun m => W n g (u m)) (Finset.mem_range.2 (Nat.succ_pos k)))
    have hccont : ∀ k, Continuous (c k) := fun k =>
      Continuous.finset_sup'_apply _ fun m _ => by unfold W; fun_prop
    have hWc : ∀ g, Continuous (fun v : Fin n → ℝ => W n g v) := fun g => by unfold W; fun_prop
    have hlim : ∀ g, Filter.Tendsto (fun k => c k g) Filter.atTop (nhds (G n V g)) := by
      intro g
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hlt : G n V g - ε < G n V g := by linarith
      obtain ⟨v, hv⟩ := exists_lt_of_lt_ciSup hlt
      have hopen : IsOpen {w : V | G n V g - ε < W n g w} :=
        isOpen_lt continuous_const ((hWc g).comp continuous_subtype_val)
      obtain ⟨m, hm⟩ := hu.exists_mem_open hopen ⟨v, hv⟩
      refine ⟨m, fun k hk => ?_⟩
      have h1 : W n g (u m) ≤ c k g :=
        Finset.le_sup' (fun m => W n g (u m)) (Finset.mem_range.2 (by omega))
      have h2 := hcG k g
      have h3 : G n V g - ε < W n g (u m) := hm
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith
    have hconv : Filter.Tendsto (fun k => ∫ g, c k g ∂(γn n)) Filter.atTop
        (nhds (∫ g, G n V g ∂(γn n))) := by
      refine tendsto_integral_of_dominated_convergence (fun g => (1 / (n : ℝ)) * R * ∑ i, |g i|)
        (fun k => (hccont k).aestronglyMeasurable)
        ((integrable_finsetSum univ fun i _ => (coord_integrable n i).abs).const_mul _)
        (fun k => Filter.Eventually.of_forall fun g => ?_) (Filter.Eventually.of_forall hlim)
      rw [Real.norm_eq_abs, abs_of_nonneg (hc0 k g)]
      exact (hcG k g).trans (G_bound hR0 hR g)
    have hcI : ∀ k, Integrable (c k) (γn n) := fun k =>
      Integrable.mono' hGI (hccont k).aestronglyMeasurable (Filter.Eventually.of_forall fun g => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hc0 k g)]; exact hcG k g)
    have hle : ∀ k, ENNReal.ofReal (∫ g, c k g ∂(γn n)) ≤
        ⨆ (s : Finset (Fin n → ℝ)) (_ : ↑s ⊆ V), ∫⁻ g, s.sup (fun h => ENNReal.ofReal (W n g h)) ∂(γn n) := by
      intro k
      classical
      let F : Finset (Fin n → ℝ) := (Finset.range (k + 1)).image (fun m => (u m : Fin n → ℝ))
      have hF : (↑F : Set (Fin n → ℝ)) ⊆ V := by
        intro x hx
        simp only [F, Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx
        obtain ⟨m, -, rfl⟩ := hx; exact (u m).2
      refine le_trans ?_ (le_iSup₂ (f := fun (s : Finset (Fin n → ℝ)) (_ : ↑s ⊆ V) =>
        ∫⁻ g, s.sup (fun h => ENNReal.ofReal (W n g h)) ∂(γn n)) F hF)
      rw [ofReal_integral_eq_lintegral_ofReal (hcI k) (Filter.Eventually.of_forall (hc0 k))]
      refine lintegral_mono fun g => ?_
      obtain ⟨m, hm, hmeq⟩ := Finset.exists_mem_eq_sup' nonempty_range_add_one (fun m => W n g (u m))
      show ENNReal.ofReal (c k g) ≤ _
      have : c k g = W n g (u m) := hmeq
      rw [this]
      exact Finset.le_sup (f := fun h => ENNReal.ofReal (W n g h)) (Finset.mem_image_of_mem _ hm)
    exact le_of_tendsto' ((ENNReal.continuous_ofReal.tendsto _).comp hconv) hle
