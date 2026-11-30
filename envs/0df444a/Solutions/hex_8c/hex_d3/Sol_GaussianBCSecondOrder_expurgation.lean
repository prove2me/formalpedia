-- Prove2me | solution 1 for GaussianBCSecondOrder.expurgation
-- status  : ACCEPTED   (prove)
-- author  : @Glitzy
-- created : 2026-11-27T15:47:56.695327+00:00
-- url     : https://prove2.me/submissions/8d62527c-8a27-43f5-b421-3c0774d7581b

import Mathlib
import Definitions.hex_d8.hex_2d.Def_GaussianBCSecondOrder_Superposition

open MeasureTheory ProbabilityTheory Filter Topology

namespace GaussianBCSecondOrder

namespace Expurgation

/-- Markov counting step. If the entries of a nonnegative `M₁ × M₂` array have average at most
`A`, and `θ B ≤ B - A` with `B > 0`, then at least `θ M₂ / 2` columns each contain at least
`θ M₁ / 2` entries that are at most `B`. -/
theorem exists_good_centers {M₁ M₂ : ℕ} (hM₁ : 0 < M₁) (e : Fin M₁ → Fin M₂ → ℝ)
    (he : ∀ a b, 0 ≤ e a b) (A B θ : ℝ) (hB : 0 < B) (hθ : 0 ≤ θ) (hθB : θ * B ≤ B - A)
    (hsum : ∑ m₁, ∑ m₂, e m₁ m₂ ≤ M₁ * M₂ * A) :
    ∃ T : Finset (Fin M₂), θ * M₂ / 2 ≤ (T.card : ℝ) ∧
      ∀ m₂ ∈ T, θ * M₁ / 2 ≤ ((Finset.univ.filter fun m₁ => e m₁ m₂ ≤ B).card : ℝ) := by
  classical
  set cnt : Fin M₂ → ℝ := fun m₂ => ((Finset.univ.filter fun m₁ => e m₁ m₂ ≤ B).card : ℝ)
    with hcnt
  have hM₁' : (0 : ℝ) < M₁ := by exact_mod_cast hM₁
  -- each column sum dominates `B` times the number of its bad entries
  have hcol : ∀ m₂, ((M₁ : ℝ) - cnt m₂) * B ≤ ∑ m₁, e m₁ m₂ := by
    intro m₂
    have h1 : ∀ m₁, B - B * (if e m₁ m₂ ≤ B then (1 : ℝ) else 0) ≤ e m₁ m₂ := by
      intro m₁
      split_ifs with h
      · have := he m₁ m₂
        linarith
      · push Not at h
        linarith
    have h2 : ∑ m₁ : Fin M₁, (B - B * (if e m₁ m₂ ≤ B then (1 : ℝ) else 0)) =
        ((M₁ : ℝ) - cnt m₂) * B := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole]
      simp [hcnt]
      ring
    rw [← h2]
    exact Finset.sum_le_sum fun m₁ _ => h1 m₁
  -- hence the total number of good entries is at least `θ M₁ M₂`
  have htotal : θ * M₁ * M₂ ≤ ∑ m₂, cnt m₂ := by
    have h1 : ∑ m₂ : Fin M₂, ((M₁ : ℝ) - cnt m₂) * B ≤ M₁ * M₂ * A := by
      refine le_trans (Finset.sum_le_sum fun m₂ _ => hcol m₂) ?_
      rw [Finset.sum_comm]
      exact hsum
    have h2 : ∑ m₂ : Fin M₂, ((M₁ : ℝ) - cnt m₂) * B = (M₂ * M₁ - ∑ m₂, cnt m₂) * B := by
      rw [← Finset.sum_mul, Finset.sum_sub_distrib]
      simp
    rw [h2] at h1
    have h3 : (M₁ : ℝ) * M₂ * (θ * B) ≤ M₁ * M₂ * (B - A) :=
      mul_le_mul_of_nonneg_left hθB (by positivity)
    have h4 : θ * M₁ * M₂ * B ≤ (∑ m₂, cnt m₂) * B := by nlinarith
    exact le_of_mul_le_mul_right h4 hB
  refine ⟨Finset.univ.filter fun m₂ => θ * M₁ / 2 ≤ cnt m₂, ?_, fun m₂ hm₂ =>
    (Finset.mem_filter.1 hm₂).2⟩
  set T := Finset.univ.filter fun m₂ => θ * M₁ / 2 ≤ cnt m₂ with hT
  have hcnt_le : ∀ m₂, cnt m₂ ≤ M₁ := by
    intro m₂
    have : (Finset.univ.filter fun m₁ => e m₁ m₂ ≤ B).card ≤ M₁ := by
      simpa using Finset.card_filter_le (Finset.univ : Finset (Fin M₁)) fun m₁ => e m₁ m₂ ≤ B
    have h' : cnt m₂ = ((Finset.univ.filter fun m₁ => e m₁ m₂ ≤ B).card : ℝ) := rfl
    rw [h']
    exact_mod_cast this
  have h1 : ∀ m₂, cnt m₂ ≤ θ * M₁ / 2 + (M₁ : ℝ) * (if θ * M₁ / 2 ≤ cnt m₂ then (1 : ℝ) else 0) := by
    intro m₂
    split_ifs with h
    · have := hcnt_le m₂
      have : 0 ≤ θ * M₁ / 2 := by positivity
      linarith
    · push Not at h
      linarith
  have h2 : ∑ m₂, cnt m₂ ≤ M₂ * (θ * M₁ / 2) + M₁ * (T.card : ℝ) := by
    refine le_trans (Finset.sum_le_sum fun m₂ _ => h1 m₂) ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole]
    simp [hT]
  have h3 : θ * M₂ / 2 * M₁ ≤ (T.card : ℝ) * M₁ := by nlinarith
  exact le_of_mul_le_mul_right h3 hM₁'

/-- The relabeled subcode of Lemma 6. The codewords are those of the original code at the
retained pairs `(g₁ m₂ m₁, g₂ m₂)`. Receiver 2 relabels its estimate of `W₂`; receiver 1 uses its
own estimate of `W₂` to choose the relabeling of its estimate of `W₁`. Estimates outside the
retained sets are sent to an arbitrary label. -/
noncomputable def subcode {n M₁ M₂ K₁ K₂ : ℕ} [Nonempty (Fin K₁)] [Nonempty (Fin K₂)]
    (code : AugCode n M₁ M₂) (g₂ : Fin K₂ → Fin M₂) (g₁ : Fin K₂ → Fin K₁ → Fin M₁) :
    Code n K₁ K₂ where
  encoder m₁ m₂ := code.encoder (g₁ m₂ m₁) (g₂ m₂)
  decoder₁ y := Function.invFun (g₁ (Function.invFun g₂ (code.decoder₁₂ y))) (code.decoder₁ y)
  decoder₂ y := Function.invFun g₂ (code.decoder₂ y)
  measurable_decoder₁ :=
    (Measurable.of_discrete (f := fun p : Fin M₂ × Fin M₁ =>
      Function.invFun (g₁ (Function.invFun g₂ p.1)) p.2)).comp
      (code.measurable_decoder₁₂.prodMk code.measurable_decoder₁)
  measurable_decoder₂ :=
    (Measurable.of_discrete (f := Function.invFun g₂)).comp code.measurable_decoder₂
  power_le _ _ := code.power_le _ _

/-- Whenever all three original estimates are correct, both new estimates are correct. -/
theorem subcode_condError_le (S₁ S₂ ρ : ℝ) {n M₁ M₂ K₁ K₂ : ℕ} [Nonempty (Fin K₁)]
    [Nonempty (Fin K₂)] (code : AugCode n M₁ M₂) (g₂ : Fin K₂ → Fin M₂)
    (g₁ : Fin K₂ → Fin K₁ → Fin M₁) (hg₂ : Function.Injective g₂)
    (hg₁ : ∀ m₂, Function.Injective (g₁ m₂)) (m₁ : Fin K₁) (m₂ : Fin K₂) :
    (subcode code g₂ g₁).condError S₁ S₂ ρ m₁ m₂ ≤
      code.augCondError S₁ S₂ ρ (g₁ m₂ m₁) (g₂ m₂) := by
  have : IsProbabilityMeasure (noiseLaw S₁ S₂ ρ n) := by
    unfold noiseLaw
    infer_instance
  unfold Code.condError AugCode.augCondError
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro z hz hgood
  apply hz
  obtain ⟨h1, h12, h2⟩ := hgood
  simp only [subcode]
  constructor
  · rw [h12, Function.leftInverse_invFun hg₂ m₂, h1, Function.leftInverse_invFun (hg₁ m₂) m₁]
  · rw [h2, Function.leftInverse_invFun hg₂ m₂]

/-- Relabeling step: given `K₂` retained cloud centers, each with `K₁` retained satellites whose
augmented conditional error is at most `B`, the relabeled subcode has maximal error at most
`B`. -/
theorem expurgate_aux (S₁ S₂ ρ B : ℝ) {n M₁ M₂ K₁ K₂ : ℕ} (code : AugCode n M₁ M₂)
    (hK₁pos : 0 < K₁) (hK₂pos : 0 < K₂) (T : Finset (Fin M₂)) (hK₂ : K₂ ≤ T.card)
    (hK₁ : ∀ m₂ ∈ T,
      K₁ ≤ (Finset.univ.filter fun m₁ => code.augCondError S₁ S₂ ρ m₁ m₂ ≤ B).card) :
    ∃ code' : Code n K₁ K₂,
      (∀ m₁ m₂, code'.condError S₁ S₂ ρ m₁ m₂ ≤ B) ∧
      ∃ (g₂ : Fin K₂ → Fin M₂) (g₁ : Fin K₂ → Fin K₁ → Fin M₁),
        Function.Injective g₂ ∧ (∀ m₂, Function.Injective (g₁ m₂)) ∧
        ∀ m₁ m₂, code'.encoder m₁ m₂ = code.encoder (g₁ m₂ m₁) (g₂ m₂) := by
  classical
  have : Nonempty (Fin K₁) := ⟨⟨0, hK₁pos⟩⟩
  have : Nonempty (Fin K₂) := ⟨⟨0, hK₂pos⟩⟩
  have hg₂T : ∀ m₂, T.orderEmbOfCardLe hK₂ m₂ ∈ T := fun m₂ => T.orderEmbOfCardLe_mem hK₂ m₂
  refine ⟨subcode code (T.orderEmbOfCardLe hK₂) (fun m₂ =>
      (Finset.univ.filter fun m₁ =>
        code.augCondError S₁ S₂ ρ m₁ (T.orderEmbOfCardLe hK₂ m₂) ≤ B).orderEmbOfCardLe
        (hK₁ _ (hg₂T m₂))), ?_, _, _, (T.orderEmbOfCardLe hK₂).injective,
      fun m₂ => (Finset.orderEmbOfCardLe _ (hK₁ _ (hg₂T m₂))).injective, fun _ _ => rfl⟩
  intro m₁ m₂
  refine le_trans (subcode_condError_le S₁ S₂ ρ code _ _ (T.orderEmbOfCardLe hK₂).injective
    (fun m₂ => (Finset.orderEmbOfCardLe _ (hK₁ _ (hg₂T m₂))).injective) m₁ m₂) ?_
  exact (Finset.mem_filter.1 (Finset.orderEmbOfCardLe_mem _ (hK₁ _ (hg₂T m₂)) m₁)).2

end Expurgation

end GaussianBCSecondOrder

open GaussianBCSecondOrder GaussianBCSecondOrder.Expurgation

theorem solution (S₁ S₂ ρ ε ξ : ℝ) (_hS₂ : 0 < S₂) (_hS : S₂ < S₁)
    (_hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hξ : ξ ∈ Set.Ioo 0 (1 - ε))
    (n M₁ M₂ : ℕ) (code : AugCode n M₁ M₂)
    (herr : code.augAvgError S₁ S₂ ρ ≤ ε + ξ / 2) :
    ∃ code' : Code n ⌈ξ / (2 * (ε + ξ)) * M₁ / 2⌉₊ ⌈ξ / (2 * (ε + ξ)) * M₂ / 2⌉₊,
      (∀ m₁ m₂, code'.condError S₁ S₂ ρ m₁ m₂ ≤ ε + ξ) ∧
      ∃ (g₂ : Fin ⌈ξ / (2 * (ε + ξ)) * M₂ / 2⌉₊ → Fin M₂)
        (g₁ : Fin ⌈ξ / (2 * (ε + ξ)) * M₂ / 2⌉₊ → Fin ⌈ξ / (2 * (ε + ξ)) * M₁ / 2⌉₊ → Fin M₁),
        Function.Injective g₂ ∧ (∀ m₂, Function.Injective (g₁ m₂)) ∧
        ∀ m₁ m₂, code'.encoder m₁ m₂ = code.encoder (g₁ m₂ m₁) (g₂ m₂) := by
  obtain ⟨hε0, _⟩ := hε
  obtain ⟨hξ0, _⟩ := hξ
  -- the message sets are nonempty because the decoders take values in them
  have hM₁ : 0 < M₁ := Fin.pos (code.decoder₁ 0)
  have hM₂ : 0 < M₂ := Fin.pos (code.decoder₂ 0)
  have hM₁' : (0 : ℝ) < M₁ := by exact_mod_cast hM₁
  have hM₂' : (0 : ℝ) < M₂ := by exact_mod_cast hM₂
  have hB : 0 < ε + ξ := by linarith
  have hθ : 0 < ξ / (2 * (ε + ξ)) := by positivity
  have hθB : ξ / (2 * (ε + ξ)) * (ε + ξ) ≤ (ε + ξ) - (ε + ξ / 2) := by
    have : ξ / (2 * (ε + ξ)) * (ε + ξ) = ξ / 2 := by
      field_simp
    linarith
  have hpos : (0 : ℝ) < M₁ * M₂ := by positivity
  have hsum : ∑ m₁, ∑ m₂, code.augCondError S₁ S₂ ρ m₁ m₂ ≤ M₁ * M₂ * (ε + ξ / 2) := by
    have h := mul_le_mul_of_nonneg_left herr hpos.le
    unfold AugCode.augAvgError at h
    rwa [← mul_assoc, mul_one_div_cancel hpos.ne', one_mul] at h
  obtain ⟨T, hT, hTgood⟩ := exists_good_centers hM₁
    (fun a b => code.augCondError S₁ S₂ ρ a b) (fun _ _ => measureReal_nonneg)
    (ε + ξ / 2) (ε + ξ) (ξ / (2 * (ε + ξ))) hB hθ.le hθB hsum
  exact expurgate_aux S₁ S₂ ρ (ε + ξ) code (Nat.ceil_pos.2 (by positivity))
    (Nat.ceil_pos.2 (by positivity)) T (Nat.ceil_le.2 hT)
    (fun m₂ hm₂ => Nat.ceil_le.2 (hTgood m₂ hm₂))
