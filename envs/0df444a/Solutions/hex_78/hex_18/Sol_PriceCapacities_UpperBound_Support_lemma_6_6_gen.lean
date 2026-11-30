-- Prove2me | solution 1 for PriceCapacities.UpperBound.Support.lemma_6_6_gen
-- status  : ACCEPTED   (prove)
-- author  : @sudarshan.shy
-- created : 2026-11-28T00:31:26.827574+00:00
-- url     : https://prove2.me/submissions/8ff0a2fe-0094-4f1d-98ba-abd29b1aefb6

import Definitions.hex_8e.hex_92.Def_PriceCapacities_UpperBound_SamplingVectors
set_option autoImplicit true
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
section
namespace CapCoreset

open Finset RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable abbrev genSub (V₀ : Submodule ℝ E) (T : Finset E) : Submodule ℝ E :=
  V₀ ⊔ Submodule.span ℝ (T : Set E)

instance genSub_fd (V₀ : Submodule ℝ E) [FiniteDimensional ℝ V₀] (T : Finset E) :
    FiniteDimensional ℝ (genSub V₀ T) := by
  unfold genSub; infer_instance

instance genSub_hop (V₀ : Submodule ℝ E) [FiniteDimensional ℝ V₀] (T : Finset E) :
    (genSub V₀ T).HasOrthogonalProjection := inferInstance

end CapCoreset
end

section
namespace CapCoreset

open Finset

lemma single_centre_of_covers {X : Type*} [PseudoMetricSpace X] (S : Finset X)
    (hS : S.Nonempty) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1 / 2) (n : ℕ) (hn : 8 / ρ ≤ 2 ^ n)
    (G : ℕ) (cov : X → ℤ → Finset X) (hcovc : ∀ y t, (cov y t).card ≤ G)
    (hcov : ∀ y t, Metric.closedBall y (2 * (2 : ℝ) ^ t) ⊆
      ⋃ w ∈ cov y t, Metric.closedBall w (ρ * (2 : ℝ) ^ t / 4)) :
    ∃ 𝓑 : Finset (X → ℝ), (∀ b ∈ 𝓑, ∀ x, 0 ≤ b x) ∧
      𝓑.card ≤ 2 * S.card + S.card * S.card * ((2 * n + 1) * G) ∧
      ∀ c : X, ∃ b ∈ 𝓑, ∃ u : ℝ, 0 ≤ u ∧ ∀ x ∈ S,
        dist x c ≤ max u (b x) ∧ max u (b x) ≤ (1 + ρ) * dist x c := by
  classical
  set tL : X × X → ℤ := fun p => Int.log 2 (ρ * dist p.1 p.2 / 4)
  set B₁ : Finset (X → ℝ) := S.image fun y => fun x => dist x y
  set B₂ : Finset (X → ℝ) := S.image fun y => fun x => (1 + ρ / 4) * dist x y
  set B₃ : Finset (X → ℝ) := (S ×ˢ S).biUnion fun p => (Finset.range (2 * n + 1)).biUnion
    fun j => (cov p.1 (tL p + j)).image fun w => fun x => dist x w + ρ * (2 : ℝ) ^ (tL p + j) / 4
  refine ⟨B₁ ∪ B₂ ∪ B₃, ?_, ?_, ?_⟩
  ·
    intro b hb x
    simp only [B₁, B₂, B₃, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion] at hb
    rcases hb with (⟨y, -, rfl⟩ | ⟨y, -, rfl⟩) | ⟨p, -, j, -, w, -, rfl⟩
    · exact dist_nonneg
    · have : 0 ≤ dist x y := dist_nonneg; positivity
    · have : 0 ≤ dist x w := dist_nonneg; positivity
  ·
    set m := S.card
    have c1 : B₁.card ≤ m := Finset.card_image_le
    have c2 : B₂.card ≤ m := Finset.card_image_le
    have c3 : B₃.card ≤ m * m * ((2 * n + 1) * G) := by
      refine (Finset.card_biUnion_le_card_mul _ _ ((2 * n + 1) * G)
        fun p _ => ?_).trans ?_
      · refine (Finset.card_biUnion_le_card_mul _ _ G fun j _ => ?_).trans ?_
        · exact Finset.card_image_le.trans (hcovc _ _)
        · rw [Finset.card_range]
      · rw [Finset.card_product]
    have hcard : (B₁ ∪ B₂ ∪ B₃).card ≤ 2 * m + m * m * ((2 * n + 1) * G) := by
      calc (B₁ ∪ B₂ ∪ B₃).card ≤ (B₁ ∪ B₂).card + B₃.card := Finset.card_union_le _ _
        _ ≤ B₁.card + B₂.card + B₃.card := by
            gcongr; exact Finset.card_union_le _ _
        _ ≤ _ := by omega
    exact hcard
  ·
    intro c
    obtain ⟨y, hyS, hy⟩ := S.exists_min_image (fun y => dist c y) hS
    set D := dist c y with hDdef
    have hD0 : 0 ≤ D := dist_nonneg
    have hDx : ∀ x ∈ S, D ≤ dist x c := fun x hx => by rw [dist_comm x]; exact hy x hx
    by_cases hDz : D = 0
    ·
      refine ⟨fun x => dist x y, Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image_of_mem _ hyS)), 0, le_rfl, fun x _ => ?_⟩
      have e : dist x c = dist x y := by
        have h1 := dist_triangle x c y
        have h2 := dist_triangle x y c
        rw [dist_comm y c, ← hDdef, hDz] at h2
        rw [← hDdef, hDz] at h1
        linarith
      rw [max_eq_right dist_nonneg, e]
      constructor
      · exact le_rfl
      · have := (dist_nonneg : 0 ≤ dist x y); nlinarith
    have hDpos : 0 < D := lt_of_le_of_ne hD0 (Ne.symm hDz)
    by_cases hmid : ∃ z ∈ S, ρ * dist y z / 4 ≤ D ∧ D ≤ 4 * dist y z / ρ
    ·
      obtain ⟨z, hzS, h1, h2⟩ := hmid
      set L := dist y z
      have hL : 0 < L := by
        by_contra hL; push Not at hL
        have : L = 0 := le_antisymm hL dist_nonneg
        rw [this, mul_zero, zero_div] at h2; linarith
      set τ := Int.log 2 D with hτ
      have hτ1 : (2 : ℝ) ^ τ ≤ D := by
        have := Int.zpow_log_le_self (b := 2) (by norm_num) hDpos; simpa using this
      have hτ2 : D < (2 : ℝ) ^ (τ + 1) := by
        have := Int.lt_zpow_succ_log_self (b := 2) (by norm_num) D; simpa using this
      have hLpos : 0 < ρ * L / 4 := by positivity
      have ht0 : tL (y, z) ≤ τ := Int.log_mono_right hLpos h1
      have htn : τ ≤ tL (y, z) + 2 * n := by
        have hA : ρ * L / 4 < (2 : ℝ) ^ (tL (y, z) + 1) := by
          have := Int.lt_zpow_succ_log_self (b := 2) (by norm_num) (ρ * L / 4); simpa using this
        have h16 : 16 / ρ ^ 2 ≤ (2 : ℝ) ^ (2 * n) := by
          have : (8 / ρ) ^ 2 ≤ ((2 : ℝ) ^ n) ^ 2 := pow_le_pow_left₀ (by positivity) hn 2
          rw [← pow_mul, mul_comm] at this
          refine le_trans ?_ this
          rw [div_pow]; gcongr; norm_num
        have hB : D ≤ ρ * L / 4 * (2 : ℝ) ^ (2 * n) := by
          calc D ≤ 4 * L / ρ := h2
            _ = ρ * L / 4 * (16 / ρ ^ 2) := by field_simp; ring
            _ ≤ _ := by gcongr
        have hC : (2 : ℝ) ^ τ < (2 : ℝ) ^ (tL (y, z) + 1 + 2 * (n : ℤ)) := by
          rw [zpow_add₀ (by norm_num), show (2 * (n : ℤ)) = ((2 * n : ℕ) : ℤ) by push_cast; ring,
            zpow_natCast]
          calc (2 : ℝ) ^ τ ≤ D := hτ1
            _ ≤ ρ * L / 4 * (2 : ℝ) ^ (2 * n) := hB
            _ < (2 : ℝ) ^ (tL (y, z) + 1) * (2 : ℝ) ^ (2 * n) := by gcongr
        have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hC
        omega
      set j : ℕ := (τ - tL (y, z)).toNat
      have hj : tL (y, z) + (j : ℤ) = τ := by
        simp only [j]; rw [Int.toNat_of_nonneg (by omega)]; ring
      have hjr : j < 2 * n + 1 := by simp only [j]; omega
      have hcball : c ∈ Metric.closedBall y (2 * (2 : ℝ) ^ τ) := by
        rw [Metric.mem_closedBall, ← hDdef]
        have : (2 : ℝ) ^ (τ + 1) = 2 * 2 ^ τ := by rw [zpow_add_one₀ (by norm_num)]; ring
        linarith
      obtain ⟨w, hw, hcw⟩ := Set.mem_iUnion₂.mp (hcov y τ hcball)
      rw [Metric.mem_closedBall] at hcw
      have hs0 : 0 < (2 : ℝ) ^ τ := by positivity
      have hcw' : dist c w ≤ ρ * 2 ^ τ / 4 := hcw
      refine ⟨fun x => dist x w + ρ * (2 : ℝ) ^ τ / 4, ?_, 0, le_rfl, fun x hx => ?_⟩
      · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(y, z),
          Finset.mem_product.mpr ⟨hyS, hzS⟩, Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hjr,
            Finset.mem_image.mpr ⟨w, ?_, ?_⟩⟩⟩)
        · rw [hj]; exact hw
        · simp only [hj]
      · have hb0 : 0 ≤ dist x w + ρ * (2 : ℝ) ^ τ / 4 := by
          have := (dist_nonneg : 0 ≤ dist x w); positivity
        rw [max_eq_right hb0]
        have t1 := dist_triangle x w c
        have t2 := dist_triangle x c w
        rw [dist_comm w c] at t1
        have hsx : (2 : ℝ) ^ τ ≤ dist x c := hτ1.trans (hDx x hx)
        constructor
        · linarith
        · nlinarith
    ·
      push Not at hmid
      refine ⟨fun x => (1 + ρ / 4) * dist x y, Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hyS)), (1 + ρ / 4) * D,
        by positivity, fun x hx => ?_⟩
      have hxc := hDx x hx
      set Lx := dist x y with hLx
      have hLx0 : 0 ≤ Lx := dist_nonneg
      have t1 : dist x c ≤ Lx + D := by
        have := dist_triangle x y c; rw [dist_comm y c] at this; linarith
      have t2 : Lx ≤ dist x c + D := dist_triangle x c y
      by_cases hnear : ρ * dist y x / 4 ≤ D
      · have hfar := hmid x hx hnear
        rw [dist_comm y x, ← hLx] at hfar
        have hLD : Lx ≤ ρ * D / 4 := by
          rw [div_lt_iff₀ hρ0] at hfar; nlinarith
        have hbu : (1 + ρ / 4) * Lx ≤ (1 + ρ / 4) * D := by
          apply mul_le_mul_of_nonneg_left _ (by positivity); nlinarith
        rw [max_eq_left hbu]
        constructor
        · nlinarith
        · nlinarith
      · push Not at hnear
        rw [dist_comm y x, ← hLx] at hnear
        constructor
        · refine le_trans ?_ (le_max_right _ _); nlinarith
        · refine max_le (by nlinarith) ?_
          nlinarith [mul_nonneg hρ0.le hLx0, mul_nonneg (mul_nonneg hρ0.le hρ0.le) hLx0]

section packing

open MeasureTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

lemma packing_card (P : Finset E) (y : E) {R δ : ℝ} (hδ : 0 < δ) (hR : 0 ≤ R)
    (hP : ∀ p ∈ P, dist p y ≤ R) (hsep : ∀ p ∈ P, ∀ p' ∈ P, p ≠ p' → δ < dist p p') :
    (P.card : ℝ) ≤ (1 + 2 * R / δ) ^ Module.finrank ℝ E := by
  classical
  letI : MeasurableSpace E := borel E
  haveI : BorelSpace E := ⟨rfl⟩
  set μ : Measure E := Measure.addHaar
  set n := Module.finrank ℝ E
  have hδ2 : 0 < δ / 2 := by positivity
  have hB0 : μ (Metric.ball (0 : E) 1) ≠ 0 := (Metric.measure_ball_pos μ _ one_pos).ne'
  have hBt : μ (Metric.ball (0 : E) 1) ≠ ⊤ := measure_ball_lt_top.ne
  have hdisj : (P : Set E).PairwiseDisjoint fun p => Metric.ball p (δ / 2) := by
    intro p hp p' hp' hne
    refine Set.disjoint_left.mpr fun z hz hz' => ?_
    rw [Metric.mem_ball] at hz hz'
    have := hsep p hp p' hp' hne
    have := dist_triangle_right p p' z
    have h1 := dist_comm p z; have h2 := dist_comm p' z
    linarith
  have hsub : (⋃ p ∈ P, Metric.ball p (δ / 2)) ⊆ Metric.ball y (R + δ / 2) := by
    intro z hz
    obtain ⟨p, hp, hz⟩ := Set.mem_iUnion₂.mp hz
    rw [Metric.mem_ball] at hz ⊢
    have := hP p hp
    have := dist_triangle z p y
    linarith
  have hmeas := measure_mono (μ := μ) hsub
  rw [measure_biUnion_finset hdisj (fun p _ => Metric.isOpen_ball.measurableSet)] at hmeas
  simp only [Measure.addHaar_ball_of_pos μ _ hδ2, Measure.addHaar_ball_of_pos μ _
    (by positivity : 0 < R + δ / 2), Finset.sum_const, nsmul_eq_mul] at hmeas
  rw [← mul_assoc, ENNReal.mul_le_mul_iff_left hB0 hBt] at hmeas
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hmeas
  have e : (1 + 2 * R / δ) ^ n = (R + δ / 2) ^ n / (δ / 2) ^ n := by
    rw [← div_pow]; congr 1; field_simp; ring
  rw [e, le_div_iff₀ (by positivity)]
  exact hmeas

lemma ball_net (y : E) {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 < δ) :
    ∃ T : Finset E, (T.card : ℝ) ≤ (1 + 2 * R / δ) ^ Module.finrank ℝ E ∧
      Metric.closedBall y R ⊆ ⋃ w ∈ T, Metric.closedBall w δ := by
  classical
  set B : ℝ := (1 + 2 * R / δ) ^ Module.finrank ℝ E
  let Sep : Finset E → Prop := fun P => (∀ p ∈ P, dist p y ≤ R) ∧
    ∀ p ∈ P, ∀ p' ∈ P, p ≠ p' → δ < dist p p'
  let good : ℕ → Prop := fun c => ∃ P : Finset E, P.card = c ∧ Sep P
  have hbound : ∀ c, good c → c ≤ ⌊B⌋₊ := by
    rintro c ⟨P, rfl, h1, h2⟩
    exact Nat.le_floor (packing_card P y hδ hR h1 h2)
  have h0 : good 0 := ⟨∅, rfl, by simp, by simp⟩
  set c := Nat.findGreatest good ⌊B⌋₊
  obtain ⟨P, hPc, hP1, hP2⟩ : good c := Nat.findGreatest_spec (Nat.zero_le _) h0
  refine ⟨P, ?_, ?_⟩
  · rw [hPc]
    have := Nat.findGreatest_le (P := good) ⌊B⌋₊
    exact (Nat.cast_le.mpr this).trans (Nat.floor_le (by positivity))
  · intro z hz
    by_contra hnot
    have hfar : ∀ w ∈ P, δ < dist z w := by
      intro w hw
      by_contra h; push Not at h
      exact hnot (Set.mem_iUnion₂.mpr ⟨w, hw, Metric.mem_closedBall.mpr h⟩)
    have hzP : z ∉ P := fun h => by have := hfar z h; simp at this; linarith
    have hgood : good (c + 1) := by
      refine ⟨insert z P, by rw [Finset.card_insert_of_notMem hzP, hPc], ?_, ?_⟩
      · intro p hp
        rcases Finset.mem_insert.mp hp with rfl | hp
        · exact Metric.mem_closedBall.mp hz
        · exact hP1 p hp
      · intro p hp p' hp' hne
        rcases Finset.mem_insert.mp hp with h | h <;>
          rcases Finset.mem_insert.mp hp' with h' | h'
        · exact absurd (h.trans h'.symm) hne
        · rw [h]; exact hfar p' h'
        · rw [h', dist_comm]; exact hfar p h
        · exact hP2 p h p' h' hne
    have := Nat.le_findGreatest (hbound _ hgood) hgood
    omega

end packing

lemma count_bound_66 (m n d G : ℕ) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1 / 2)
    (hn : (2 : ℝ) ^ n < 16 / ρ) (hG : (G : ℝ) ≤ (1 + 16 / ρ) ^ d) :
    (2 * m + m * m * ((2 * n + 1) * G) : ℝ) ≤ (m + 1) ^ 2 * (2 / ρ) ^ (3 * d + 5) := by
  set Y : ℝ := 2 / ρ with hY
  have hY4 : 4 < Y := by rw [hY, lt_div_iff₀ hρ0]; linarith
  have hY1 : 1 ≤ Y := by linarith
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hG0 : (0 : ℝ) ≤ G := Nat.cast_nonneg G
  have hY2 : 16 ≤ Y ^ 2 := by nlinarith
  have hY3 : 16 * Y ≤ Y ^ 3 := by
    have := mul_le_mul_of_nonneg_left hY2 (by linarith : (0 : ℝ) ≤ Y)
    calc 16 * Y = Y * 16 := by ring
      _ ≤ Y * Y ^ 2 := this
      _ = Y ^ 3 := by ring
  have h16 : 1 + 16 / ρ ≤ Y ^ 3 := by
    have e : 16 / ρ = 8 * Y := by rw [hY]; ring
    rw [e]
    linarith
  have hGY : (G : ℝ) ≤ Y ^ (3 * d) := by
    rw [pow_mul]; exact hG.trans (pow_le_pow_left₀ (by positivity) h16 d)
  have hnY : (2 * n + 1 : ℝ) ≤ Y ^ 4 := by
    have hnn : (n : ℝ) < 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self
    have h1 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    have e : 16 / ρ = 8 * Y := by rw [hY]; ring
    have h3 : (24 : ℝ) * Y ≤ Y ^ 4 := by
      have h64 : (64 : ℝ) ≤ Y ^ 3 := by linarith
      have := mul_le_mul_of_nonneg_left h64 (by linarith : (0 : ℝ) ≤ Y)
      calc 24 * Y ≤ Y * 64 := by linarith
        _ ≤ Y * Y ^ 3 := this
        _ = Y ^ 4 := by ring
    rw [e] at hn
    linarith
  have hprod : (2 * n + 1 : ℝ) * G ≤ Y ^ 4 * Y ^ (3 * d) :=
    mul_le_mul hnY hGY hG0 (by positivity)
  have hYp : Y ≤ Y ^ 4 * Y ^ (3 * d) := by
    calc Y = Y ^ 1 := (pow_one Y).symm
      _ ≤ Y ^ (4 + 3 * d) := pow_le_pow_right₀ hY1 (by omega)
      _ = Y ^ 4 * Y ^ (3 * d) := pow_add _ _ _
  have e5 : (Y : ℝ) ^ (3 * d + 5) = Y * (Y ^ 4 * Y ^ (3 * d)) := by ring
  have hP0 : (0 : ℝ) ≤ (2 * n + 1) * G := by positivity
  have hm2 : (m : ℝ) * m ≤ (m + 1) ^ 2 := by nlinarith
  have hm3 : 2 * (m : ℝ) ≤ 2 * (m + 1) ^ 2 := by nlinarith
  calc (2 * m + m * m * ((2 * n + 1) * G) : ℝ)
      ≤ 2 * (m + 1) ^ 2 + (m + 1) ^ 2 * ((2 * n + 1) * G) := by
        have := mul_le_mul_of_nonneg_right hm2 hP0; linarith
    _ ≤ (m + 1) ^ 2 * (2 * (Y ^ 4 * Y ^ (3 * d))) := by
        have := mul_le_mul_of_nonneg_left hprod (by positivity : (0 : ℝ) ≤ (m + 1) ^ 2)
        have h2 : (2 : ℝ) ≤ Y ^ 4 * Y ^ (3 * d) := by linarith
        have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ (m + 1) ^ 2)
        nlinarith
    _ ≤ (m + 1) ^ 2 * Y ^ (3 * d + 5) := by
        rw [e5]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have : 0 ≤ Y ^ 4 * Y ^ (3 * d) := by positivity
        nlinarith

theorem lemma_6_6_gen {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (S : Finset E) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1 / 2) :
    ∃ 𝓑 : Finset (E → ℝ), (∀ b ∈ 𝓑, ∀ x, 0 ≤ b x) ∧
      Real.log 𝓑.card ≤
        5 * (Real.log (S.card + 1) + (Module.finrank ℝ E + 1) * Real.log (2 / ρ)) ∧
      ∀ c : E, ∃ b ∈ 𝓑, ∃ u : ℝ, 0 ≤ u ∧ ∀ x ∈ S,
        dist x c ≤ max u (b x) ∧ max u (b x) ≤ (1 + ρ) * dist x c := by
  classical
  set d := Module.finrank ℝ E
  have hY0 : 0 ≤ Real.log (2 / ρ) := Real.log_nonneg (by rw [le_div_iff₀ hρ0]; linarith)
  have hm0 : 0 ≤ Real.log ((S.card : ℝ) + 1) := Real.log_nonneg (by
    have : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _; linarith)
  have hRHS : 0 ≤ 5 * (Real.log (S.card + 1) + (d + 1) * Real.log (2 / ρ)) := by positivity
  rcases S.eq_empty_or_nonempty with hS | hS
  · refine ⟨{fun _ => 0}, by simp, ?_, ?_⟩
    · simp only [Finset.card_singleton, Nat.cast_one, Real.log_one]; exact hRHS
    · intro c; exact ⟨_, Finset.mem_singleton_self _, 0, le_rfl, by simp [hS]⟩
  have hex : ∃ n : ℕ, 8 / ρ ≤ 2 ^ n :=
    (pow_unbounded_of_one_lt (8 / ρ) (by norm_num : (1 : ℝ) < 2)).imp fun _ h => h.le
  set n := Nat.find hex with hndef
  have hn : 8 / ρ ≤ 2 ^ n := Nat.find_spec hex
  have hn16 : (2 : ℝ) ^ n < 16 / ρ := by
    have h8 : 1 < 8 / ρ := by rw [lt_div_iff₀ hρ0]; linarith
    obtain ⟨n', hn'⟩ : ∃ n', n = n' + 1 := by
      refine Nat.exists_eq_succ_of_ne_zero fun h0 => ?_
      have := hn; rw [h0, pow_zero] at this; linarith
    have hlt : ¬ 8 / ρ ≤ 2 ^ n' := Nat.find_min hex (by omega)
    push Not at hlt
    rw [hn', pow_succ]
    have : 16 / ρ = 8 / ρ * 2 := by ring
    rw [this]; linarith
  set G : ℕ := ⌊(1 + 16 / ρ) ^ d⌋₊
  have hball : ∀ (y : E) (t : ℤ), ∃ T : Finset E, T.card ≤ G ∧
      Metric.closedBall y (2 * (2 : ℝ) ^ t) ⊆ ⋃ w ∈ T, Metric.closedBall w (ρ * (2 : ℝ) ^ t / 4) := by
    intro y t
    obtain ⟨T, hT, hcov⟩ := ball_net y (R := 2 * (2 : ℝ) ^ t) (δ := ρ * (2 : ℝ) ^ t / 4)
      (by positivity) (by positivity)
    have e : 1 + 2 * (2 * (2 : ℝ) ^ t) / (ρ * 2 ^ t / 4) = 1 + 16 / ρ := by
      field_simp; ring
    rw [e] at hT
    exact ⟨T, Nat.le_floor hT, hcov⟩
  choose cov hcovc hcov using hball
  obtain ⟨𝓑, h𝓑0, hcard, h𝓑⟩ := single_centre_of_covers S hS hρ0 hρ n hn G cov hcovc hcov
  refine ⟨𝓑, h𝓑0, ?_, h𝓑⟩
  set m := S.card
  have hG : (G : ℝ) ≤ (1 + 16 / ρ) ^ d := Nat.floor_le (by positivity)
  have hreal : (𝓑.card : ℝ) ≤ (m + 1) ^ 2 * (2 / ρ) ^ (3 * d + 5) := by
    refine le_trans ?_ (count_bound_66 m n d G hρ0 hρ hn16 hG)
    exact_mod_cast hcard
  rcases Nat.eq_zero_or_pos 𝓑.card with h0 | h0
  · rw [h0, Nat.cast_zero, Real.log_zero]; exact hRHS
  · calc Real.log 𝓑.card ≤ Real.log ((m + 1) ^ 2 * (2 / ρ) ^ (3 * d + 5)) :=
        Real.log_le_log (by exact_mod_cast h0) hreal
      _ = 2 * Real.log (m + 1) + (3 * d + 5) * Real.log (2 / ρ) := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
        push_cast; ring
      _ ≤ _ := by nlinarith

namespace PD83

variable {X : Type*} [PseudoMetricSpace X] (S : Finset X) (γ : ℝ) (H : ℕ)

end PD83

section proj
variable {d : ℕ}

end proj

namespace RefClustering

variable {X : Type*} [PseudoMetricSpace X] {k z : ℕ} [NeZero k] {P : WSet X} {αref : ℝ}
  (A : RefClustering k z P αref)

end RefClustering

namespace RefClustering

variable {X : Type*} [PseudoMetricSpace X] {k z : ℕ} [NeZero k] {P : WSet X} {αref : ℝ}
  (A : RefClustering k z P αref)

end RefClustering

namespace RefClustering
variable {X : Type*} [PseudoMetricSpace X] {k z : ℕ} [NeZero k] {P : WSet X} {αref : ℝ}
  (A : RefClustering k z P αref)

end RefClustering

namespace L72
variable {k : ℕ} {ιM : Type*}

end L72

namespace L94
variable {k κ z : ℕ} {ιM : Type*}

end L94

namespace A94

end A94

end CapCoreset
end

open CapCoreset
theorem solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (S : Finset E) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1 / 2) :
    ∃ 𝓑 : Finset (E → ℝ), (∀ b ∈ 𝓑, ∀ x, 0 ≤ b x) ∧
      Real.log 𝓑.card ≤
        5 * (Real.log (S.card + 1) + (Module.finrank ℝ E + 1) * Real.log (2 / ρ)) ∧
      ∀ c : E, ∃ b ∈ 𝓑, ∃ u : ℝ, 0 ≤ u ∧ ∀ x ∈ S,
        dist x c ≤ max u (b x) ∧ max u (b x) ≤ (1 + ρ) * dist x c := by
  exact CapCoreset.lemma_6_6_gen S hρ0 hρ
