-- Prove2me | solution 1 for FoundationsML.MultiClass.feature_map_essential_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T17:44:10.424589+00:00
-- url     : https://prove2.me/submissions/208976b3-a7f1-4015-b4b5-02f678bc64ae

import Mathlib

open MeasureTheory

namespace KH

open UniformSpace

variable {X Hb : Type*} [MeasurableSpace X] [NormedAddCommGroup Hb] [InnerProductSpace ℝ Hb]

/-- measurability of inner products against completion vectors -/
lemma meas_inner_completion (Φ : X → Hb)
    (hΦmeas : ∀ w : Hb, Measurable (fun x => (inner (𝕜 := ℝ) w (Φ x) : ℝ)))
    (w : Completion Hb) :
    Measurable (fun x => (inner (𝕜 := ℝ) w ((Φ x : Completion Hb)) : ℝ)) := by
  have hw : w ∈ closure (Set.range ((↑) : Hb → Completion Hb)) :=
    Completion.denseRange_coe w
  obtain ⟨s, hs, hlim⟩ := mem_closure_iff_seq_limit.1 hw
  choose v hv using hs
  refine measurable_of_tendsto_metrizable (f := fun n x => (inner (𝕜 := ℝ) (s n) ((Φ x : Completion Hb)) : ℝ)) ?_ ?_
  · intro n
    have : (fun x => (inner (𝕜 := ℝ) (s n) ((Φ x : Completion Hb)) : ℝ)) =
        fun x => (inner (𝕜 := ℝ) (v n) (Φ x) : ℝ) := by
      funext x; rw [← hv n, Completion.inner_coe]
    rw [this]; exact hΦmeas (v n)
  · rw [tendsto_pi_nhds]; intro x
    exact (hlim.inner tendsto_const_nhds)


variable (D : Measure X) (Φ : X → Hb)

/-- directions that are a.e. orthogonal to the features -/
def N : Submodule ℝ (Completion Hb) where
  carrier := {w | ∀ᵐ x ∂D, (inner (𝕜 := ℝ) w ((Φ x : Completion Hb)) : ℝ) = 0}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    filter_upwards [ha, hb] with x h1 h2
    rw [inner_add_left, h1, h2, add_zero]
  zero_mem' := by simp
  smul_mem' := by
    intro c a ha
    simp only [Set.mem_ofPred_eq] at *
    filter_upwards [ha] with x h1
    rw [inner_smul_left, h1]; simp

lemma mem_N {w : Completion Hb} :
    w ∈ N D Φ ↔ ∀ᵐ x ∂D, (inner (𝕜 := ℝ) w ((Φ x : Completion Hb)) : ℝ) = 0 := Iff.rfl

lemma N_isClosed : IsClosed (N D Φ : Set (Completion Hb)) := by
  refine isClosed_of_closure_subset fun w hw => ?_
  obtain ⟨s, hs, hlim⟩ := mem_closure_iff_seq_limit.1 hw
  have hall : ∀ᵐ x ∂D, ∀ n, (inner (𝕜 := ℝ) (s n) ((Φ x : Completion Hb)) : ℝ) = 0 :=
    ae_all_iff.2 fun n => hs n
  show ∀ᵐ x ∂D, _
  filter_upwards [hall] with x hx
  have ht : Filter.Tendsto (fun n => (inner (𝕜 := ℝ) (s n) ((Φ x : Completion Hb)) : ℝ))
      Filter.atTop (nhds (inner (𝕜 := ℝ) w ((Φ x : Completion Hb)))) :=
    hlim.inner tendsto_const_nhds
  simp only [hx] at ht
  exact (tendsto_nhds_unique ht tendsto_const_nhds)

lemma N_perp_perp : (N D Φ)ᗮᗮ = N D Φ := by
  rw [Submodule.orthogonal_orthogonal_eq_closure]
  exact Submodule.ext fun w => by
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, (N_isClosed D Φ).closure_eq]; rfl

/-- the essential subspace -/
noncomputable abbrev H0 : Submodule ℝ (Completion Hb) := (N D Φ)ᗮ

noncomputable def φ (x : X) : Completion Hb := (H0 D Φ).starProjection (Φ x : Completion Hb)

noncomputable def res (x : X) : Completion Hb := (Φ x : Completion Hb) - φ D Φ x

lemma φ_mem (x : X) : φ D Φ x ∈ H0 D Φ := Submodule.starProjection_apply_mem _ _

lemma res_mem_N (x : X) : res D Φ x ∈ N D Φ := by
  have := Submodule.sub_starProjection_mem_orthogonal (K := H0 D Φ) (Φ x : Completion Hb)
  rw [N_perp_perp] at this; exact this


lemma inner_sq_le (u : Completion Hb) (hu : ‖u‖ ≤ 1) (r : ℝ) (hΦr : ∀ x, ‖Φ x‖ ≤ r) (x : X) :
    ‖(inner (𝕜 := ℝ) u ((Φ x : Completion Hb)) : ℝ) ^ 2‖ ≤ r ^ 2 := by
  have h1 : |(inner (𝕜 := ℝ) u ((Φ x : Completion Hb)) : ℝ)| ≤ r := by
    calc _ ≤ ‖u‖ * ‖(Φ x : Completion Hb)‖ := abs_real_inner_le_norm _ _
      _ ≤ 1 * r := by
          rw [Completion.norm_coe]
          exact mul_le_mul hu (hΦr x) (norm_nonneg _) zero_le_one
      _ = r := one_mul r
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) h1 2

lemma H0_separable [IsProbabilityMeasure D]
    (hΦmeas : ∀ w : Hb, Measurable (fun x => (inner (𝕜 := ℝ) w (Φ x) : ℝ)))
    (r : ℝ) (hΦr : ∀ x, ‖Φ x‖ ≤ r) :
    ∃ Q : Set (Completion Hb), Q.Countable ∧ Q ⊆ H0 D Φ ∧
      (H0 D Φ : Set (Completion Hb)) ⊆ closure Q := by
  obtain ⟨w, b, hb⟩ := exists_hilbertBasis ℝ (H0 D Φ)
  set v : w → Completion Hb := fun i => ((b i : H0 D Φ) : Completion Hb) with hv
  have hvo : Orthonormal ℝ v := b.orthonormal.comp_linearIsometry (H0 D Φ).subtypeₗᵢ
  let g : w → X → ℝ := fun i x => (inner (𝕜 := ℝ) (v i) ((Φ x : Completion Hb)) : ℝ) ^ 2
  have gmeas : ∀ i, Measurable (g i) := fun i => (meas_inner_completion Φ hΦmeas (v i)).pow_const 2
  have gint : ∀ i, Integrable (g i) D := fun i =>
    Integrable.of_bound (gmeas i).aestronglyMeasurable (r ^ 2)
      (Filter.Eventually.of_forall fun x => inner_sq_le Φ (v i) (hvo.1 i).le r hΦr x)
  let c : w → ℝ := fun i => ∫ x, g i x ∂D
  have cnn : 0 ≤ c := fun i => integral_nonneg fun x => sq_nonneg _
  have csum : ∀ u : Finset w, ∑ i ∈ u, c i ≤ r ^ 2 := by
    intro u
    rw [← integral_finsetSum u fun i _ => gint i]
    calc ∫ x, ∑ i ∈ u, g i x ∂D ≤ ∫ x, r ^ 2 ∂D := by
          refine integral_mono (integrable_finsetSum u fun i _ => gint i)
            (integrable_const _) fun x => ?_
          have := hvo.sum_inner_products_le (s := u) ((Φ x : Completion Hb))
          simp only [Real.norm_eq_abs, sq_abs, Completion.norm_coe] at this
          refine this.trans ?_
          exact pow_le_pow_left₀ (norm_nonneg _) (hΦr x) 2
      _ = r ^ 2 := by simp
  have hsum : Summable c := summable_of_sum_le cnn csum
  have cpos : ∀ i, c i ≠ 0 := by
    intro i hci
    have hae : g i =ᵐ[D] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) (gint i)).1 hci
    have hmem : v i ∈ N D Φ := by
      show ∀ᵐ x ∂D, _
      filter_upwards [hae] with x hx
      simpa [g] using hx
    have h0 : (inner (𝕜 := ℝ) (v i) (v i) : ℝ) = 0 :=
      Submodule.inner_right_of_mem_orthogonal hmem (b i).2
    have := hvo.1 i
    rw [real_inner_self_eq_norm_sq, this] at h0
    norm_num at h0
  have hwc : (Set.univ : Set w).Countable := by
    have := hsum.countable_support
    convert this
    ext i; simp [cpos i]
  have : Countable w := Set.countable_univ_iff.1 hwc
  have hsep : TopologicalSpace.IsSeparable (Set.univ : Set (H0 D Φ)) := by
    have h1 : TopologicalSpace.IsSeparable
        (Submodule.span ℝ (Set.range b) : Set (H0 D Φ)) :=
      (Set.countable_range b).isSeparable.span
    have h2 := h1.closure
    rw [← Submodule.topologicalClosure_coe, b.dense_span] at h2
    simpa using h2
  obtain ⟨Q', hQ'c, hQ'd⟩ := hsep
  refine ⟨Subtype.val '' Q', hQ'c.image _, ?_, ?_⟩
  · rintro _ ⟨q, -, rfl⟩; exact q.2
  · intro x hx
    have : (⟨x, hx⟩ : H0 D Φ) ∈ closure Q' := hQ'd (Set.mem_univ _)
    exact image_closure_subset_closure_image continuous_subtype_val ⟨_, this, rfl⟩


lemma norm_sq_eq_iSup {Q : Set (Completion Hb)} [Nonempty Q] (v : Completion Hb)
    (hv : v ∈ closure Q) :
    ‖v‖ ^ 2 = ⨆ q : Q, (2 * (inner (𝕜 := ℝ) v (q : Completion Hb) : ℝ) - ‖(q : Completion Hb)‖ ^ 2) := by
  have key : ∀ q : Completion Hb,
      2 * (inner (𝕜 := ℝ) v q : ℝ) - ‖q‖ ^ 2 = ‖v‖ ^ 2 - ‖v - q‖ ^ 2 := by
    intro q; rw [norm_sub_sq_real]; ring
  have hle : ∀ q : Q, 2 * (inner (𝕜 := ℝ) v (q : Completion Hb) : ℝ) - ‖(q : Completion Hb)‖ ^ 2
      ≤ ‖v‖ ^ 2 := fun q => by rw [key]; nlinarith [sq_nonneg ‖v - q‖]
  refine le_antisymm ?_ (ciSup_le hle)
  refine le_of_forall_lt fun t ht => ?_
  have hε : 0 < ‖v‖ ^ 2 - t := by linarith
  obtain ⟨q, hq, hd⟩ := Metric.mem_closure_iff.1 hv (Real.sqrt (‖v‖ ^ 2 - t))
    (Real.sqrt_pos.2 hε)
  refine lt_of_lt_of_le ?_ (le_ciSup ⟨‖v‖ ^ 2, by rintro _ ⟨q, rfl⟩; exact hle q⟩ ⟨q, hq⟩)
  simp only [key]
  rw [dist_eq_norm] at hd
  have h2 : ‖v - q‖ ^ 2 < ‖v‖ ^ 2 - t := by
    have := pow_lt_pow_left₀ hd (norm_nonneg _) (two_ne_zero)
    rwa [Real.sq_sqrt hε.le] at this
  linarith

end KH

open KH UniformSpace in
theorem solution
    {X Hb : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    [NormedAddCommGroup Hb] [InnerProductSpace ℝ Hb] (Φ : X → Hb)
    (hΦmeas : ∀ w : Hb, Measurable (fun x => (inner (𝕜 := ℝ) w (Φ x) : ℝ)))
    (r : ℝ) (hr : 0 ≤ r) (hΦr : ∀ x, ‖Φ x‖ ≤ r) :
    ∃ (H0 : Submodule ℝ (UniformSpace.Completion Hb)) (Q : Set (UniformSpace.Completion Hb))
      (φ : X → UniformSpace.Completion Hb) (a : X → ℝ) (Rel : X → X → Prop),
      Q.Countable ∧ Q ⊆ H0 ∧ (H0 : Set (UniformSpace.Completion Hb)) ⊆ closure Q ∧
      (∀ x, φ x ∈ H0) ∧
      (∀ u, Measurable (fun x => (inner (𝕜 := ℝ) u (φ x) : ℝ))) ∧ Measurable a ∧
      (∀ x, 0 ≤ a x ∧ ‖φ x‖ ^ 2 + a x ^ 2 = r ^ 2) ∧
      (∀ x y, Rel x y → Rel y x) ∧ (∀ y, D {x | Rel x y} = 0) ∧
      ∀ w : Hb, ∃ u ∈ H0, ‖u‖ ≤ ‖w‖ ∧
        (∀ᵐ x ∂D, (inner (𝕜 := ℝ) w (Φ x) : ℝ) = inner (𝕜 := ℝ) u (φ x)) ∧
        ∀ (n : ℕ) (z : Fin n → X), (∀ i j, i ≠ j → ¬ Rel (z i) (z j)) →
          ∃ c : Fin n → ℝ, ‖u‖ ^ 2 + ∑ i, c i ^ 2 ≤ ‖w‖ ^ 2 ∧
            ∀ i, (inner (𝕜 := ℝ) w (Φ (z i)) : ℝ) = inner (𝕜 := ℝ) u (φ (z i)) + c i * a (z i) := by
  obtain ⟨Q, hQc, hQs, hQd⟩ := H0_separable D Φ hΦmeas r hΦr
  set P := (H0 D Φ).starProjection with hP
  have hφle : ∀ x, ‖KH.φ D Φ x‖ ≤ r := fun x =>
    ((H0 D Φ).norm_starProjection_apply_le _).trans (by rw [Completion.norm_coe]; exact hΦr x)
  -- measurability of ⟪u, φ x⟫
  have hmeasu : ∀ u : Completion Hb, Measurable (fun x => (inner (𝕜 := ℝ) u (KH.φ D Φ x) : ℝ)) := by
    intro u
    have : (fun x => (inner (𝕜 := ℝ) u (KH.φ D Φ x) : ℝ)) =
        fun x => (inner (𝕜 := ℝ) (P u) ((Φ x : Completion Hb)) : ℝ) := by
      funext x; exact (Submodule.inner_starProjection_left_eq_right _ _ _).symm
    rw [this]; exact meas_inner_completion Φ hΦmeas _
  have hQne : Nonempty Q := by
    obtain ⟨q, hq⟩ := mem_closure_iff.1 (hQd (H0 D Φ).zero_mem) Set.univ isOpen_univ trivial
    exact ⟨⟨q, hq.2⟩⟩
  have : Countable Q := hQc.to_subtype
  have hnorm_meas : Measurable (fun x => ‖KH.φ D Φ x‖ ^ 2) := by
    have : (fun x => ‖KH.φ D Φ x‖ ^ 2) = fun x => ⨆ q : Q,
        (2 * (inner (𝕜 := ℝ) (KH.φ D Φ x) (q : Completion Hb) : ℝ) - ‖(q : Completion Hb)‖ ^ 2) := by
      funext x; exact norm_sq_eq_iSup _ (hQd (φ_mem D Φ x))
    rw [this]
    refine Measurable.iSup fun q => ?_
    refine (measurable_const.mul ?_).sub measurable_const
    have := hmeasu (q : Completion Hb)
    simpa [real_inner_comm] using this
  refine ⟨H0 D Φ, Q, KH.φ D Φ, fun x => Real.sqrt (r ^ 2 - ‖KH.φ D Φ x‖ ^ 2),
    fun x y => (inner (𝕜 := ℝ) (res D Φ x) (res D Φ y) : ℝ) ≠ 0,
    hQc, hQs, hQd, φ_mem D Φ, hmeasu, (measurable_const.sub hnorm_meas).sqrt, ?_, ?_, ?_, ?_⟩
  · intro x
    refine ⟨Real.sqrt_nonneg _, ?_⟩
    have : ‖KH.φ D Φ x‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hφle x) 2
    rw [Real.sq_sqrt (by linarith)]; ring
  · intro x y h; rwa [real_inner_comm]
  · intro y
    have hy : ∀ᵐ x ∂D, (inner (𝕜 := ℝ) (res D Φ y) ((Φ x : Completion Hb)) : ℝ) = 0 :=
      res_mem_N D Φ y
    refine measure_mono_null ?_ (ae_iff.1 hy)
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    intro h0; apply hx
    rw [real_inner_comm]
    have h1 : (inner (𝕜 := ℝ) (res D Φ y) (KH.φ D Φ x) : ℝ) = 0 :=
      Submodule.inner_right_of_mem_orthogonal (res_mem_N D Φ y) (φ_mem D Φ x)
    unfold res at h0 ⊢
    rw [inner_sub_right, h0]
    simp only [res] at h1
    rw [h1, sub_zero]
  · intro w
    set W : Completion Hb := (w : Completion Hb) with hW
    set u := P W with hu
    set d := W - u with hd
    have huH : u ∈ H0 D Φ := Submodule.starProjection_apply_mem _ _
    have hdN : d ∈ N D Φ := by
      have := Submodule.sub_starProjection_mem_orthogonal (K := H0 D Φ) W
      rw [N_perp_perp] at this; exact this
    have hres_perp : ∀ x, (inner (𝕜 := ℝ) u (res D Φ x) : ℝ) = 0 := fun x =>
      Submodule.inner_left_of_mem_orthogonal (res_mem_N D Φ x) huH
    have hdφ : ∀ x, (inner (𝕜 := ℝ) d (KH.φ D Φ x) : ℝ) = 0 := fun x =>
      Submodule.inner_right_of_mem_orthogonal hdN (φ_mem D Φ x)
    have hΦsplit : ∀ x, (Φ x : Completion Hb) = KH.φ D Φ x + res D Φ x := fun x => by
      simp [res]
    -- basic identity
    have hid : ∀ x, (inner (𝕜 := ℝ) w (Φ x) : ℝ) =
        inner (𝕜 := ℝ) u (KH.φ D Φ x) + inner (𝕜 := ℝ) d (res D Φ x) := by
      intro x
      rw [← Completion.inner_coe, ← hW, show W = u + d by simp [hd], inner_add_left,
        hΦsplit x, inner_add_right, inner_add_right, hres_perp, hdφ]
      ring
    refine ⟨u, huH, ?_, ?_, ?_⟩
    · rw [← Completion.norm_coe w]; exact (H0 D Φ).norm_starProjection_apply_le _
    · have hdae : ∀ᵐ x ∂D, (inner (𝕜 := ℝ) d ((Φ x : Completion Hb)) : ℝ) = 0 := hdN
      filter_upwards [hdae] with x hx
      rw [hid x]
      have : (inner (𝕜 := ℝ) d (res D Φ x) : ℝ) = 0 := by
        rw [hΦsplit x, inner_add_right, hdφ] at hx; linarith
      rw [this, add_zero]
    · intro n z hz
      classical
      set a : X → ℝ := fun x => Real.sqrt (r ^ 2 - ‖KH.φ D Φ x‖ ^ 2) with ha
      have hres_le : ∀ x, ‖res D Φ x‖ ≤ a x := by
        intro x
        have hpy : ‖(Φ x : Completion Hb)‖ ^ 2 = ‖KH.φ D Φ x‖ ^ 2 + ‖res D Φ x‖ ^ 2 := by
          have hφr : (inner (𝕜 := ℝ) (KH.φ D Φ x) (res D Φ x) : ℝ) = 0 :=
            Submodule.inner_left_of_mem_orthogonal (res_mem_N D Φ x) (φ_mem D Φ x)
          rw [hΦsplit x, norm_add_sq_real, hφr]
          ring
        rw [Completion.norm_coe] at hpy
        have : ‖res D Φ x‖ ^ 2 ≤ r ^ 2 - ‖KH.φ D Φ x‖ ^ 2 := by
          have := pow_le_pow_left₀ (norm_nonneg _) (hΦr x) 2; linarith
        exact Real.le_sqrt_of_sq_le this
      let ρv : Fin n → Completion Hb := fun i => res D Φ (z i)
      let c : Fin n → ℝ := fun i => (inner (𝕜 := ℝ) d (ρv i) : ℝ) / a (z i)
      refine ⟨c, ?_, ?_⟩
      · -- Bessel
        let I := {i : Fin n // ρv i ≠ 0}
        let e : I → Completion Hb := fun i => ‖ρv i.1‖⁻¹ • ρv i.1
        have he : Orthonormal ℝ e := by
          rw [orthonormal_iff_ite]
          intro i j
          by_cases hij : i = j
          · subst hij
            rw [if_pos rfl]
            simp only [e]
            rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
            have : ‖ρv i.1‖ ≠ 0 := norm_ne_zero_iff.2 i.2
            field_simp
          · have hne : i.1 ≠ j.1 := fun h => hij (Subtype.ext h)
            have h0 : (inner (𝕜 := ℝ) (ρv i.1) (ρv j.1) : ℝ) = 0 := by
              by_contra h; exact hz _ _ hne h
            simp [e, hij, real_inner_smul_left, real_inner_smul_right, h0]
        have hbes := he.sum_inner_products_le (s := Finset.univ) d
        have hc_le : ∀ i : Fin n, c i ^ 2 ≤
            if h : ρv i ≠ 0 then (inner (𝕜 := ℝ) (e ⟨i, h⟩) d : ℝ) ^ 2 else 0 := by
          intro i
          by_cases h : ρv i ≠ 0
          · rw [dif_pos h]
            have hpos : 0 < ‖ρv i‖ := norm_pos_iff.2 h
            have hale : ‖ρv i‖ ≤ a (z i) := hres_le (z i)
            simp only [c, e, div_pow, real_inner_comm d]
            rw [real_inner_smul_right, mul_pow, inv_pow, inv_mul_eq_div]
            exact div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hpos 2)
              (pow_le_pow_left₀ hpos.le hale 2)
          · rw [dif_neg h]
            push Not at h
            simp [c, h]
        have hsum : ∑ i, c i ^ 2 ≤ ‖d‖ ^ 2 := by
          calc ∑ i, c i ^ 2 ≤ ∑ i : Fin n,
                (if h : ρv i ≠ 0 then (inner (𝕜 := ℝ) (e ⟨i, h⟩) d : ℝ) ^ 2 else 0) :=
                Finset.sum_le_sum fun i _ => hc_le i
            _ = ∑ i : I, (inner (𝕜 := ℝ) (e i) d : ℝ) ^ 2 := by
                rw [← Fintype.sum_subtype_add_sum_subtype (fun i => ρv i ≠ 0)]
                simp only [Subtype.coe_eta]
                rw [add_eq_left.2 (Finset.sum_eq_zero fun i _ => dif_neg i.2)]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [dif_pos i.2]
            _ ≤ ‖d‖ ^ 2 := by simpa [Real.norm_eq_abs, sq_abs] using hbes
        have hpyth : ‖W‖ ^ 2 = ‖u‖ ^ 2 + ‖d‖ ^ 2 := by
          have hud : (inner (𝕜 := ℝ) u d : ℝ) = 0 := by
            rw [real_inner_comm]; exact Submodule.inner_right_of_mem_orthogonal hdN huH
          rw [show W = u + d by simp [hd], norm_add_sq_real, hud]
          ring
        rw [← Completion.norm_coe w, ← hW, hpyth]; linarith
      · intro i
        rw [hid (z i)]
        congr 1
        by_cases h0 : a (z i) = 0
        · have : ρv i = 0 := norm_eq_zero.1 (le_antisymm ((hres_le (z i)).trans h0.le)
            (norm_nonneg _))
          simp only [c, h0, div_zero, zero_mul]
          show (inner (𝕜 := ℝ) d (ρv i) : ℝ) = 0
          rw [this, inner_zero_right]
        · simp only [c]; rw [div_mul_cancel₀ _ h0]

