-- Prove2me | solution 1 for NearestDSM.lemma_3_16_equivClass_proximity
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-15T22:35:09.860682+00:00
-- url     : https://prove2.me/submissions/3080667d-39e1-433a-9479-507df0a25e53

import Mathlib
import Definitions.hex_87.hex_69.Def_NearestDSM_Fres
import Definitions.hex_e0.hex_b9.Def_NearestDSM_equivClass
import Definitions.hex_a8.hex_51.Def_HoffmanBound_ErrorBound_Model
import Theorems.hex_5d.hex_5a.Thm_NearestDSM_lemma_3_2
import Theorems.hex_73.hex_fc.Thm_HoffmanBound_ErrorBound_hoffman_theorem

open Classical NearestDSM Matrix

private lemma hoffman_bound {n : ℕ} {ι : Type*} [Fintype ι]
    (g : ι → Dual n) (h : ι → ℝ) (hP_ne : ({z : Dual n | ∀ i, inner ℝ (g i) z ≤ h i}).Nonempty) :
    ∃ C > (0 : ℝ), ∀ x : Dual n, ∀ δ ≥ (0 : ℝ), (∀ i, inner ℝ (g i) x ≤ h i + δ) →
      Metric.infDist x {z : Dual n | ∀ i, inner ℝ (g i) z ≤ h i} ≤ C * δ := by
  let toDual : (Fin ((n + 1) + n) → ℝ) → Dual n := fun v => WithLp.toLp 2 (v ∘ finSumFinEquiv)
  let toDualLin : (Fin ((n + 1) + n) → ℝ) →ₗ[ℝ] Dual n := ⟨⟨toDual, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  let fromDual : Dual n → (Fin ((n + 1) + n) → ℝ) := fun y => WithLp.ofLp y ∘ finSumFinEquiv.symm
  have htoFrom (y : Dual n) : toDual (fromDual y) = y := by ext j; simp [toDual, fromDual]
  let eI := Fintype.equivFin ι
  let A : Matrix (Fin (Fintype.card ι)) (Fin ((n + 1) + n)) ℝ := fun k l => WithLp.ofLp (g (eI.symm k)) (finSumFinEquiv.symm l)
  let b : Fin (Fintype.card ι) → ℝ := fun k => h (eI.symm k)
  have hAv (k : Fin (Fintype.card ι)) (v : Fin ((n + 1) + n) → ℝ) : (A *ᵥ v) k = inner ℝ (g (eI.symm k)) (toDual v) := by
    rw [PiLp.inner_apply, ← finSumFinEquiv.symm.sum_comp]; simp [A, toDual, mulVec, dotProduct, mul_comm]
  obtain ⟨z₀, hz₀⟩ := hP_ne
  have hcons : (HoffmanBound.ErrorBound.solutionSet A b).Nonempty := ⟨fromDual z₀, fun k => by rw [hAv, htoFrom]; exact hz₀ (eI.symm k)⟩
  let Fn : (Fin ((n + 1) + n) → ℝ) → ℝ := fun v => ‖toDual v‖
  let Fm : (Fin (Fintype.card ι) → ℝ) → ℝ := fun w => ‖w‖
  have hFn : HoffmanBound.ErrorBound.IsPosHomogeneous Fn :=
    ⟨continuous_norm.comp toDualLin.continuous_of_finiteDimensional, fun _ => norm_nonneg _,
      fun v => ⟨fun hv => by
        have h0 : toDual v = 0 := norm_eq_zero.mp hv
        ext l; simpa [toDual] using congr_arg (fun z : Dual n => WithLp.ofLp z (finSumFinEquiv.symm l)) h0,
        by rintro rfl; simp [Fn, toDual]⟩,
      fun α hα v => by dsimp only [Fn]; rw [show toDual (α • v) = α • toDual v from rfl, norm_smul, Real.norm_eq_abs, abs_of_nonneg hα]⟩
  have hFm : HoffmanBound.ErrorBound.IsPosHomogeneous Fm :=
    ⟨continuous_norm, fun _ => norm_nonneg _, fun _ => norm_eq_zero,
      fun α hα w => by dsimp only [Fm]; rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hα]⟩
  obtain ⟨c, hc_pos, hc⟩ := HoffmanBound.ErrorBound.hoffman_theorem A b hcons Fn Fm hFn hFm
  refine ⟨c, hc_pos, fun x δ hδ hx => ?_⟩
  obtain ⟨x₀, hx₀, hx₀_le⟩ := hc (fromDual x)
  have hsol : toDual x₀ ∈ {z : Dual n | ∀ i, inner ℝ (g i) z ≤ h i} := fun i => by
    have h1 := hx₀ (eI i); rw [hAv] at h1; simpa [b, eI] using h1
  have hFm_le : Fm (HoffmanBound.ErrorBound.posPartVec (A *ᵥ fromDual x - b)) ≤ δ :=
    (pi_norm_le_iff_of_nonneg hδ).mpr fun k => by
      have hle := hx (eI.symm k); rw [← htoFrom x, ← hAv] at hle
      simp only [HoffmanBound.ErrorBound.posPartVec, Pi.sub_apply, Real.norm_eq_abs]
      exact abs_le.mpr ⟨by linarith [le_max_right ((A *ᵥ fromDual x) k - b k) 0], max_le (by linarith) hδ⟩
  calc Metric.infDist x {z : Dual n | ∀ i, inner ℝ (g i) z ≤ h i}
      ≤ dist x (toDual x₀) := Metric.infDist_le_dist_of_mem hsol
    _ = Fn (fromDual x - x₀) := by dsimp only [Fn]; rw [dist_eq_norm]; congr 1; ext j; simp [toDual, fromDual]
    _ ≤ c * Fm (HoffmanBound.ErrorBound.posPartVec (A *ᵥ fromDual x - b)) := hx₀_le
    _ ≤ c * δ := mul_le_mul_of_nonneg_left hFm_le hc_pos.le

theorem solution {n : ℕ} (Xh : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (ys : Dual n) (hs : Fres Xh ys = 0) :
    ∃ ε₁ > (0 : ℝ), ∃ κ₁ > (0 : ℝ), ∀ y : Dual n,
      Metric.infDist y (equivClass Xh ys) < ε₁ →
        ∀ yt ∈ equivClass Xh y, Metric.infDist yt (equivClass Xh ys) ≤ κ₁ * Metric.infDist y (equivClass Xh ys) := by
  let _ := hs
  let rowA : Fin (n + 1) × Fin (n + 1) → Dual n := fun p => WithLp.toLp 2 fun i => Amat n i p
  have hinner_A (p : Fin (n + 1) × Fin (n + 1)) (z : Dual n) : inner ℝ (rowA p) z = ((Amat n)ᵀ *ᵥ WithLp.ofLp z) p := by
    rw [PiLp.inner_apply]; simp [rowA, RCLike.inner_apply, mulVec, dotProduct, mul_comm]
  let B : ℝ := 1 + ∑ p : Fin (n + 1) × Fin (n + 1), ‖rowA p‖
  have hB_pos : 0 < B := by positivity
  have hY_lip (y z : Dual n) (a b : Fin (n + 1)) : |Ymat Xh y a b - Ymat Xh z a b| ≤ B * ‖y - z‖ := by
    have hsub : Ymat Xh y a b - Ymat Xh z a b = inner ℝ (rowA (a, b)) (y - z) := by
      rw [hinner_A, Ymat, Ymat, add_sub_add_left_eq_sub]
      change ((Amat n)ᵀ *ᵥ WithLp.ofLp y - (Amat n)ᵀ *ᵥ WithLp.ofLp z) (a, b) = _; rw [← mulVec_sub]; rfl
    rw [hsub]
    have hrow_le : ‖rowA (a, b)‖ ≤ B := by have h1 := Finset.single_le_sum (fun p _ => norm_nonneg (rowA p)) (Finset.mem_univ (a, b)); linarith
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hrow_le (norm_nonneg _))
  let g : Bool × (Fin (n + 1) × Fin (n + 1)) → Dual n := fun q =>
    if q.1 then rowA q.2 else if 0 < Xmat Xh ys q.2.1 q.2.2 then -(rowA q.2) else 0
  let h : Bool × (Fin (n + 1) × Fin (n + 1)) → ℝ := fun q =>
    if q.1 then Xmat Xh ys q.2.1 q.2.2 - Xh q.2.1 q.2.2
    else if 0 < Xmat Xh ys q.2.1 q.2.2 then -(Xmat Xh ys q.2.1 q.2.2 - Xh q.2.1 q.2.2) else 0
  have hP_eq : equivClass Xh ys = {z : Dual n | ∀ q, inner ℝ (g q) z ≤ h q} := by
    ext z; simp only [Set.mem_ofPred_eq]; have h32 := (lemma_3_2 Xh ys z).out 0 1; rw [h32]; constructor
    · rintro hz ⟨b, p⟩
      have hnn : 0 ≤ Xmat Xh ys p.1 p.2 := le_max_right _ _
      cases b
      · dsimp only [g, h]; simp only [Bool.false_eq_true, ↓reduceIte]
        split_ifs with hpos
        · rw [inner_neg_left, hinner_A, (hz p).1 hpos]
        · simp
      · dsimp only [g, h]; simp only [↓reduceIte, hinner_A]
        rcases hnn.eq_or_lt with h0 | hpos
        · exact (hz p).2 h0.symm
        · exact ((hz p).1 hpos).le
    · intro hz p; have ht := hz (true, p); have hf := hz (false, p)
      simp only [g, h, ↓reduceIte, Bool.false_eq_true, hinner_A] at ht hf
      refine ⟨fun hpos => ?_, fun _ => ht⟩
      simp only [if_pos hpos, inner_neg_left, hinner_A] at hf; linarith
  have hP_ne : ({z : Dual n | ∀ q, inner ℝ (g q) z ≤ h q}).Nonempty := ⟨ys, hP_eq ▸ rfl⟩
  obtain ⟨C, hC_pos, hHoff⟩ := hoffman_bound g h hP_ne
  let S : Finset (Fin (n + 1) × Fin (n + 1)) := Finset.univ.filter fun p => 0 < Xmat Xh ys p.1 p.2
  obtain ⟨ε₁, hε₁_pos, hpersist⟩ : ∃ ε₁ > (0 : ℝ), ∀ zStar ∈ equivClass Xh ys, ∀ y : Dual n,
      ‖y - zStar‖ < ε₁ → ∀ a b, 0 < Xmat Xh ys a b → 0 < Xmat Xh y a b := by
    by_cases hS : S.Nonempty
    · let m : ℝ := S.inf' hS fun p => Xmat Xh ys p.1 p.2
      have hm : 0 < m := (Finset.lt_inf'_iff hS).mpr fun p hp => (Finset.mem_filter.mp hp).2
      refine ⟨m / (2 * B), by positivity, fun zStar hzStar y hy a b hpos => ?_⟩
      have hm_le : m ≤ Xmat Xh ys a b := Finset.inf'_le (fun p : Fin (n + 1) × Fin (n + 1) => Xmat Xh ys p.1 p.2) (Finset.mem_filter.mpr ⟨Finset.mem_univ (a, b), hpos⟩)
      have hz_eq : Xmat Xh zStar a b = Xmat Xh ys a b := congrFun (congrFun hzStar a) b
      have hz_pos : 0 < Ymat Xh zStar a b := by have h1 : 0 < Xmat Xh zStar a b := hz_eq ▸ hpos; rwa [Xmat, lt_max_iff, lt_self_iff_false, or_false] at h1
      have hYz : Ymat Xh zStar a b = Xmat Xh ys a b := by rw [← hz_eq, Xmat, max_eq_left hz_pos.le]
      have hlt : |Ymat Xh y a b - Ymat Xh zStar a b| < m := (hY_lip y zStar a b).trans_lt (by
        have : B * ‖y - zStar‖ < B * (m / (2 * B)) := mul_lt_mul_of_pos_left hy hB_pos
        have : B * (m / (2 * B)) = m / 2 := by field_simp
        linarith [half_lt_self hm])
      rw [Xmat, lt_max_iff]; left; linarith [(abs_lt.mp hlt).1]
    · exact ⟨1, one_pos, fun _ _ _ _ a b hpos => False.elim (hS ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩⟩)⟩
  refine ⟨ε₁, hε₁_pos, C * B + 1, by positivity, fun y hy yt hyt => ?_⟩
  have hP_cl : IsClosed (equivClass Xh ys) := by rw [hP_eq, Set.ofPred_forall]; exact isClosed_iInter fun q => isClosed_le (innerSL ℝ (g q)).continuous continuous_const
  obtain ⟨zStar, hzStar, hdist⟩ := hP_cl.exists_infDist_eq_dist ⟨ys, rfl⟩ y
  set δ : ℝ := Metric.infDist y (equivClass Xh ys); have hδ_nn : 0 ≤ δ := Metric.infDist_nonneg; have hnorm_yz : ‖y - zStar‖ = δ := by rw [← dist_eq_norm, ← hdist]
  let y' : Dual n := zStar + (yt - y)
  have hviol : ∀ q, inner ℝ (g q) y' ≤ h q + B * δ := fun q => by
    have hzStar_q : inner ℝ (g q) zStar ≤ h q := (hP_eq ▸ hzStar) q
    have h32_yt := (lemma_3_2 Xh y yt).out 0 1
    have h32_yy := (lemma_3_2 Xh y y).out 0 1
    have hd_zero {a b : Fin (n + 1)} (hpy : 0 < Xmat Xh y a b) : inner ℝ (rowA (a, b)) (yt - y) = 0 := by
      have h1 := (h32_yt.mp hyt (a, b)).1 hpy; have h2 := (h32_yy.mp rfl (a, b)).1 hpy
      rw [inner_sub_right, hinner_A, hinner_A]; linarith
    rcases q with ⟨b, p⟩; cases b
    · by_cases hpos : 0 < Xmat Xh ys p.1 p.2
      · have hpy := hpersist zStar hzStar y (hnorm_yz.trans_lt hy) p.1 p.2 hpos
        simp only [g, Bool.false_eq_true, ↓reduceIte, if_pos hpos, inner_neg_left] at hzStar_q ⊢
        rw [show y' = zStar + (yt - y) from rfl, inner_add_right, hd_zero hpy, add_zero]
        linarith [mul_nonneg hB_pos.le hδ_nn]
      · simp only [g, h, Bool.false_eq_true, ↓reduceIte, if_neg hpos, inner_zero_left, zero_add]; exact mul_nonneg hB_pos.le hδ_nn
    · by_cases hpy : 0 < Xmat Xh y p.1 p.2
      · simp only [g, ↓reduceIte] at hzStar_q ⊢
        rw [show y' = zStar + (yt - y) from rfl, inner_add_right, hd_zero hpy, add_zero]
        linarith [mul_nonneg hB_pos.le hδ_nn]
      · have hX0 : Xmat Xh y p.1 p.2 = 0 := le_antisymm (not_lt.mp hpy) (le_max_right _ _)
        have hY_yt : Ymat Xh yt p.1 p.2 ≤ 0 := by
          have := (h32_yt.mp hyt p).2 hX0; rw [hX0, zero_sub] at this; unfold Ymat; linarith
        have hdiff : ‖y' - yt‖ = δ := by rw [show y' - yt = -(y - zStar) by dsimp only [y']; abel, norm_neg, hnorm_yz]
        have hY_y' : Ymat Xh y' p.1 p.2 ≤ B * δ := by linarith [(abs_le.mp (hdiff ▸ hY_lip y' yt p.1 p.2)).2, hY_yt]
        have hlhs : inner ℝ (g (true, p)) y' - h (true, p) = Ymat Xh y' p.1 p.2 - Xmat Xh ys p.1 p.2 := by simp only [g, h, ↓reduceIte, hinner_A]; unfold Ymat; ring
        have hXys_nn : 0 ≤ Xmat Xh ys p.1 p.2 := le_max_right _ _
        rw [← sub_le_iff_le_add', hlhs]; linarith [hY_y', hXys_nn]
  have hinf_y' : Metric.infDist y' (equivClass Xh ys) ≤ C * (B * δ) := by rw [hP_eq]; exact hHoff y' (B * δ) (mul_nonneg hB_pos.le hδ_nn) hviol
  have hdist_yy' : dist yt y' = δ := by rw [dist_eq_norm, show yt - y' = y - zStar by dsimp only [y']; abel, hnorm_yz]
  calc Metric.infDist yt (equivClass Xh ys) ≤ Metric.infDist y' (equivClass Xh ys) + dist yt y' := Metric.infDist_le_infDist_add_dist
    _ ≤ C * (B * δ) + δ := add_le_add hinf_y' hdist_yy'.le
    _ = (C * B + 1) * δ := by ring
