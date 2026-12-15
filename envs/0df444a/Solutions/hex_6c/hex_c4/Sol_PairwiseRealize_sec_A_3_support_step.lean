-- Prove2me | solution 1 for PairwiseRealize.sec_A_3_support_step
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T00:25:51.911572+00:00
-- url     : https://prove2.me/submissions/fd960297-acaa-41fe-aa7f-5e2cdb439372

import Mathlib
import Definitions.hex_16.hex_16.Def_PairwiseRealize_Model

open PairwiseRealize

lemma PR_Tmap_add (n : ℕ) (f g : Feat n → ℝ) : Tmap n (f + g) = Tmap n f + Tmap n g := by
  funext t
  rcases t with _ | i | p <;> simp [Tmap] <;> ring

lemma PR_Tmap_smul (n : ℕ) (c : ℝ) (f : Feat n → ℝ) : Tmap n (c • f) = c • Tmap n f := by
  funext t
  rcases t with _ | i | p <;> simp [Tmap] <;> ring

lemma PR_Tmap_zero (n : ℕ) : Tmap n (0 : Feat n → ℝ) = 0 := by
  funext t
  rcases t with _ | i | p <;> simp [Tmap]

lemma PR_Tmap_sum (n : ℕ) (U : Finset (Row n)) (p : Row n → ℝ) (f : Row n → Feat n → ℝ) :
    Tmap n (∑ x ∈ U, p x • f x) = ∑ x ∈ U, p x • Tmap n (f x) := by
  classical
  induction U using Finset.induction_on with
  | empty => simp [PR_Tmap_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, PR_Tmap_add, PR_Tmap_smul, ih]

lemma PR_vvec_eq (n : ℕ) (x : Row n) : vvec n x = Tmap n (wvec n x) := by
  funext t
  rcases t with _ | i | p
  · simp [Tmap, vvec, wvec]
  · simp only [Tmap, vvec, wvec, sgn]; try ring
  · simp only [Tmap, vvec, wvec, sgn]; try ring

lemma PR_vR_eq (n : ℕ) (x : Row n) : vR n x = Tmap n (wR n x) := by
  funext t
  have h := congrFun (PR_vvec_eq n x) t
  unfold vR
  rw [h]
  rcases t with _ | i | p <;> simp [Tmap, wR]

lemma PR_Tmap_inj (n : ℕ) : Function.Injective (Tmap (R := ℝ) n) := by
  intro f g h
  have h0 : f Feat.total = g Feat.total := by
    have := congrFun h (Sum.inl ()); simpa [Tmap] using this
  have h1 : ∀ i, f (Feat.single i) = g (Feat.single i) := by
    intro i
    have := congrFun h (Sum.inr (Sum.inl i)); simp only [Tmap] at this; linarith
  funext t
  rcases t with u | i | p
  · cases u; exact h0
  · exact h1 i
  · have := congrFun h (Sum.inr (Sum.inr p)); simp only [Tmap] at this
    have a := h1 p.1.1; have b := h1 p.1.2
    linarith

lemma PR_centered_fun (n : ℕ) (U : Finset (Row n)) (b : Feat n → ℤ) (a : Row n → ℝ) :
    centered n U b = ∑ x ∈ U, a x • vE n x ↔
      (2 : ℝ) • Tmap n (fun g => (b g : ℝ)) = ∑ x ∈ U, (a x + 1) • vR n x := by
  unfold centered vE
  rw [sub_eq_iff_eq_add, ← Finset.sum_add_distrib]
  constructor
  · intro h
    have h2 := congrArg WithLp.ofLp h
    funext t
    have h3 := congrFun h2 t
    simp only [WithLp.ofLp_sum, WithLp.ofLp_add, WithLp.ofLp_smul, Finset.sum_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul] at h3
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    rw [h3]
    apply Finset.sum_congr rfl; intros; ring
  · intro h
    apply (WithLp.ofLp_injective 2)
    funext t
    have h3 := congrFun h t
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply] at h3
    simp only [WithLp.ofLp_sum, WithLp.ofLp_add, WithLp.ofLp_smul, Finset.sum_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    rw [h3]
    apply Finset.sum_congr rfl; intros; ring

lemma PR_zono_convex (n : ℕ) (W : Finset (Row n)) : Convex ℝ (zonotope n W) := by
  rintro y ⟨a, ha, rfl⟩ y' ⟨a', ha', rfl⟩ s t hs ht hst
  refine ⟨fun x => s * a x + t * a' x, ?_, ?_⟩
  · intro x hx
    have := (convex_Icc (-1 : ℝ) 1) (ha x hx) (ha' x hx) hs ht hst
    simpa [smul_eq_mul] using this
  · simp [add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum]

lemma PR_zono_closed (n : ℕ) (W : Finset (Row n)) : IsClosed (zonotope n W) := by
  have h : zonotope n W = (fun a : Row n → ℝ => ∑ x ∈ W, a x • vE n x) ''
      (Set.pi Set.univ fun _ => Set.Icc (-1 : ℝ) 1) := by
    ext y
    constructor
    · rintro ⟨a, ha, rfl⟩
      classical
      refine ⟨fun x => if x ∈ W then a x else 0, ?_, ?_⟩
      · intro x _
        by_cases hx : x ∈ W
        · simpa [hx] using ha x hx
        · simp [hx]
      · apply Finset.sum_congr rfl
        intro x hx; simp [hx]
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a, fun x _ => ha x (Set.mem_univ _), rfl⟩
  rw [h]
  apply IsCompact.isClosed
  apply IsCompact.image (isCompact_univ_pi fun _ => isCompact_Icc)
  fun_prop

lemma PR_quad (n : ℕ) (v z : Feat n → ℝ) :
    z ⬝ᵥ (Matrix.vecMulVec v v).mulVec z = (v ⬝ᵥ z) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, pow_two, Finset.mul_sum,
    Finset.sum_mul]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  ring

open scoped RealInnerProductSpace in
theorem solution (n : ℕ) (U R : Finset (Row n)) (hRU : R ⊆ U) (L : ℝ)
    (hRL : (R.card : ℝ) ≤ L)
    (hG : ((2 * L) • (1 : Matrix (Feat n) (Feat n) ℝ) -
      ∑ x ∈ R, Matrix.vecMulVec (vR n x) (vR n x)).PosSemidef)
    (F0 : Row n → Bool) (b : Feat n → ℤ)
    (hball : Metric.closedBall (centered n U b) (4 * L) ⊆ zonotope n U) :
    let tR : EuclideanSpace ℝ (Feat n) := ∑ x ∈ R, (2 * (bv (F0 x) : ℝ) - 1) • vE n x
    (∃ y ∈ zonotope n (U \ R), centered n U b = tR + y) ∧
    ∃ p : Row n → ℝ, (∀ x ∈ U \ R, p x ∈ Set.Icc (0 : ℝ) 1) ∧
      (fun f => (b f : ℝ)) = ∑ x ∈ R, (bv (F0 x) : ℝ) • wR n x + ∑ x ∈ U \ R, p x • wR n x := by
  classical
  intro tR
  have hL : 0 ≤ L := le_trans (Nat.cast_nonneg _) hRL
  have h1 : ∃ y ∈ zonotope n (U \ R), centered n U b = tR + y := by
    refine ⟨centered n U b - tR, ?_, by abel⟩
    by_contra hnot
    obtain ⟨f, u, hfu, huf⟩ :=
      geometric_hahn_banach_closed_point (PR_zono_convex n _) (PR_zono_closed n _) hnot
    set z := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Feat n))).symm f with hz
    have hfz : ∀ w, f w = ⟪z, w⟫ := fun w => (InnerProductSpace.toDual_symm_apply).symm
    set q : Row n → ℝ := fun x => f (vE n x) with hq
    have ha : ∑ x ∈ U \ R, |q x| < u := by
      have := hfu (∑ x ∈ U \ R, (if 0 ≤ q x then (1 : ℝ) else -1) • vE n x)
        ⟨fun x => if 0 ≤ q x then 1 else -1, by
          intro x _; dsimp only; split_ifs <;> simp, rfl⟩
      rw [map_sum] at this
      refine lt_of_le_of_lt (le_of_eq ?_) this
      apply Finset.sum_congr rfl
      intro x _
      rw [map_smul, smul_eq_mul]
      split_ifs with h
      · rw [abs_of_nonneg h]; simp [hq]
      · rw [abs_of_neg (not_le.mp h)]; simp [hq]
    -- ball step
    have hb : f (centered n U b) + 4 * L * ‖z‖ ≤ ∑ x ∈ U, |q x| := by
      set w : EuclideanSpace ℝ (Feat n) := (4 * L) • (‖z‖⁻¹ • z) with hw
      have hwn : ‖w‖ ≤ 4 * L := by
        rw [hw, norm_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith : (0:ℝ) ≤ 4 * L)]
        have : ‖‖z‖⁻¹‖ * ‖z‖ ≤ 1 := by
          rw [norm_inv, norm_norm]
          by_cases h0 : ‖z‖ = 0
          · simp [h0]
          · rw [inv_mul_cancel₀ h0]
        nlinarith
      have hmem : centered n U b + w ∈ Metric.closedBall (centered n U b) (4 * L) := by
        rw [Metric.mem_closedBall, dist_eq_norm]; simpa using hwn
      obtain ⟨a, haI, heq⟩ := hball hmem
      have hfw : f w = 4 * L * ‖z‖ := by
        rw [hfz, hw, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq]
        by_cases h0 : ‖z‖ = 0
        · simp [h0]
        · field_simp
      have h2 : f (centered n U b + w) = ∑ x ∈ U, a x * q x := by
        rw [heq, map_sum]
        apply Finset.sum_congr rfl
        intro x _; rw [map_smul, smul_eq_mul]
      rw [map_add, hfw] at h2
      rw [h2]
      apply Finset.sum_le_sum
      intro x hx
      have := haI x hx
      rw [Set.mem_Icc] at this
      calc a x * q x ≤ |a x * q x| := le_abs_self _
        _ = |a x| * |q x| := abs_mul _ _
        _ ≤ 1 * |q x| := by
            apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
            exact abs_le.mpr this
        _ = |q x| := one_mul _
    -- quadratic bound
    have hqz : ∀ x, q x = vR n x ⬝ᵥ z.ofLp := by
      intro x
      simp only [hq, hfz, vE, PiLp.inner_apply, dotProduct]
      apply Finset.sum_congr rfl
      intro t _
      simp [mul_comm]
    have hzz : z.ofLp ⬝ᵥ z.ofLp = ‖z‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
      simp [dotProduct, sq]
    have hq2 : ∑ x ∈ R, (q x) ^ 2 ≤ 2 * L * ‖z‖ ^ 2 := by
      have := hG.dotProduct_mulVec_nonneg z.ofLp
      simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec,
        Matrix.one_mulVec, dotProduct_smul, Matrix.sum_mulVec, dotProduct_sum, PR_quad,
        smul_eq_mul, hzz] at this
      have h3 : ∑ x ∈ R, (q x) ^ 2 = ∑ x ∈ R, (vR n x ⬝ᵥ z.ofLp) ^ 2 :=
        Finset.sum_congr rfl fun x _ => by rw [hqz]
      linarith
    set S := ∑ x ∈ R, |q x| with hS
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hcs : S ^ 2 ≤ L * (2 * L * ‖z‖ ^ 2) := by
      have h4 := sq_sum_le_card_mul_sum_sq (s := R) (f := fun x => |q x|)
      simp only [sq_abs] at h4
      calc S ^ 2 ≤ (R.card : ℝ) * ∑ x ∈ R, (q x) ^ 2 := h4
        _ ≤ L * (2 * L * ‖z‖ ^ 2) := by
          apply mul_le_mul hRL hq2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) hL
    have hS15 : S ≤ 3 / 2 * (L * ‖z‖) := by
      by_contra hc
      push Not at hc
      have hn : 0 ≤ L * ‖z‖ := mul_nonneg hL (norm_nonneg _)
      nlinarith
    have htR : -S ≤ f tR := by
      show -S ≤ f (∑ x ∈ R, (2 * (bv (F0 x) : ℝ) - 1) • vE n x)
      rw [map_sum, hS, ← Finset.sum_neg_distrib]
      apply Finset.sum_le_sum
      intro x _
      rw [map_smul, smul_eq_mul]
      cases F0 x
      · have h2 : (2 * ((bv false : ℤ) : ℝ) - 1) = -1 := by simp [bv]
        rw [h2]; have := le_abs_self (q x); linarith
      · have h2 : (2 * ((bv true : ℤ) : ℝ) - 1) = 1 := by simp [bv]; norm_num
        rw [h2]; have := neg_abs_le (q x); linarith
    rw [map_sub] at huf
    have hsplit : ∑ x ∈ U, |q x| = ∑ x ∈ U \ R, |q x| + S := (Finset.sum_sdiff hRU).symm
    have hn : 0 ≤ L * ‖z‖ := mul_nonneg hL (norm_nonneg _)
    linarith
  refine ⟨h1, ?_⟩
  obtain ⟨y, ⟨a, haI, rfl⟩, hc⟩ := h1
  set a' : Row n → ℝ := fun x => if x ∈ R then (2 * (bv (F0 x) : ℝ) - 1) else a x with ha'
  have hc' : centered n U b = ∑ x ∈ U, a' x • vE n x := by
    rw [hc, ← Finset.sum_sdiff hRU, add_comm]
    congr 1
    · apply Finset.sum_congr rfl
      intro x hx
      have : x ∉ R := (Finset.mem_sdiff.mp hx).2
      simp [ha', this]
    · apply Finset.sum_congr rfl
      intro x hx
      simp [ha', hx]
  rw [PR_centered_fun] at hc'
  refine ⟨fun x => (a x + 1) / 2, ?_, ?_⟩
  · intro x hx
    have := haI x hx
    simp only [Set.mem_Icc] at this ⊢
    constructor <;> linarith [this.1, this.2]
  · apply PR_Tmap_inj n
    have e1 : ∑ x ∈ R, (bv (F0 x) : ℝ) • wR n x + ∑ x ∈ U \ R, ((a x + 1) / 2) • wR n x
        = ∑ x ∈ U, ((a' x + 1) / 2) • wR n x := by
      rw [← Finset.sum_sdiff hRU, add_comm]
      congr 1
      · apply Finset.sum_congr rfl
        intro x hx
        have : x ∉ R := (Finset.mem_sdiff.mp hx).2
        simp [ha', this]
      · apply Finset.sum_congr rfl
        intro x hx
        simp only [ha', hx, if_true]; congr 1; ring
    rw [e1, PR_Tmap_sum]
    have : (2 : ℝ) • Tmap n (fun g => (b g : ℝ)) =
        (2 : ℝ) • ∑ x ∈ U, ((a' x + 1) / 2) • Tmap n (wR n x) := by
      rw [hc', Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro x _
      rw [smul_smul, PR_vR_eq]; congr 1; ring
    exact smul_right_injective _ (two_ne_zero) this
