-- Prove2me | solution 1 for SliceLinearity.Tests.lemma_4_9
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T10:30:44.584247+00:00
-- url     : https://prove2.me/submissions/ee7a292a-2f1b-4a8b-acec-ef1508e9bfb7

import Mathlib
import Definitions.hex_d8.hex_e5.Def_SliceLinearity_Tests_FiniteFourier

set_option autoImplicit false

open SliceLinearity.Tests

namespace P2M_c05d527a

open Complex
open scoped Pointwise

/-- Orthogonality of additive characters. -/
lemma sum_char_mul_conj {V : Type*} [AddCommGroup V] [Fintype V] (χ ψ : AddChar V ℂ) :
    ∑ x, χ x * (starRingEnd ℂ) (ψ x) = if χ = ψ then (Fintype.card V : ℂ) else 0 := by
  classical
  have h : ∀ x, χ x * (starRingEnd ℂ) (ψ x) = (χ * ψ⁻¹) x := by
    intro x
    rw [AddChar.mul_apply, AddChar.inv_apply, AddChar.map_neg_eq_conj]
  simp_rw [h]
  rw [AddChar.sum_eq_ite]
  have hiff : (χ * ψ⁻¹ = 0) ↔ χ = ψ := by
    rw [← AddChar.one_eq_zero, mul_inv_eq_one]
  by_cases hcp : χ = ψ
  · rw [if_pos (hiff.2 hcp), if_pos hcp]
  · rw [if_neg (fun h' => hcp (hiff.1 h')), if_neg hcp]

/-- Pairing a family of coefficients against the character inner products. -/
lemma sum_conj_mul_innerV {V : Type*} [AddCommGroup V] [Fintype V] (m : V → ℝ) (h : V → ℂ)
    (w : AddChar V ℂ → ℂ) :
    ∑ ψ : AddChar V ℂ, (starRingEnd ℂ) (w ψ) * innerV m h (fun x => ψ x) =
      innerV m h (fun x => ∑ ψ : AddChar V ℂ, w ψ * ψ x) := by
  unfold innerV
  simp_rw [Finset.mul_sum, map_sum, map_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun ψ _ => ?_
  ring

lemma fourierV_sum {V : Type*} [AddCommGroup V] [Fintype V] (w : AddChar V ℂ → ℂ)
    (χ : AddChar V ℂ) :
    fourierV (fun x => ∑ ψ : AddChar V ℂ, w ψ * ψ x) χ = w χ := by
  classical
  unfold fourierV
  have hV : (Fintype.card V : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [mul_assoc, ← Finset.mul_sum, sum_char_mul_conj]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  field_simp

lemma main {V : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V] (μ ν : V → ℝ)
    (hμ : (∀ x, 0 < μ x) ∧ ∑ x, μ x = 1)
    (hν : (∀ x, 0 ≤ ν x) ∧ ∑ x, ν x = 1) (C ε : ℝ) (hC : 0 < C) (hε : 0 < ε)
    (hmom : ∀ u : V → ℂ, normV ν u ^ 2 ≤ C ^ 2 * normV μ u ^ 2 + ε ^ 2 * fourierL1V u ^ 2)
    (f : V → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) :
    ∃ g : V → ℂ, normV μ g ≤ C ∧
      ∀ ψ : AddChar V ℂ, ‖innerV ν f (fun x => ψ x) - innerV μ g (fun x => ψ x)‖ ≤ ε := by
  classical
  -- the linear map `g ↦ (⟨g, ψ⟩_μ)_ψ`
  let L : (V → ℂ) →ₗ[ℝ] (AddChar V ℂ → ℂ) :=
    { toFun := fun g ψ => innerV μ g (fun x => ψ x)
      map_add' := by
        intro g₁ g₂
        ext ψ
        simp only [innerV, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro r g
        ext ψ
        simp only [innerV, Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [Complex.real_smul]
        ring }
  have hL : ∀ g ψ, L g ψ = innerV μ g (fun x => ψ x) := fun _ _ => rfl
  let a : AddChar V ℂ → ℂ := fun ψ => innerV ν f (fun x => ψ x)
  let B : Set (V → ℂ) := {g | ∑ x, μ x * ‖g x‖ ^ 2 ≤ C ^ 2}
  let Bx : Set (AddChar V ℂ → ℂ) := Metric.closedBall 0 ε
  let T : Set (AddChar V ℂ → ℂ) := L '' B + Bx
  suffices ha : a ∈ T by
    obtain ⟨y, ⟨g, hgB, rfl⟩, e, heB, hge⟩ := ha
    refine ⟨g, ?_, fun ψ => ?_⟩
    · unfold normV
      rw [show C = Real.sqrt (C ^ 2) from (Real.sqrt_sq hC.le).symm]
      exact Real.sqrt_le_sqrt hgB
    · have h1 : a ψ - L g ψ = e ψ := by
        rw [← hge]; simp
      have h2 : ‖e ψ‖ ≤ ε := by
        have := norm_le_pi_norm e ψ
        have h3 : ‖e‖ ≤ ε := by simpa [Bx] using heB
        linarith
      have h4 : innerV ν f (fun x => ψ x) - innerV μ g (fun x => ψ x) = e ψ := h1
      rw [h4]; exact h2
  -- convexity and compactness of `T`
  have hBconv : Convex ℝ B := by
    intro g₁ hg₁ g₂ hg₂ s t hs ht hst
    simp only [B, Set.mem_ofPred_eq] at hg₁ hg₂ ⊢
    have key : ∀ x, ‖(s • g₁ + t • g₂) x‖ ^ 2 ≤ s * ‖g₁ x‖ ^ 2 + t * ‖g₂ x‖ ^ 2 := by
      intro x
      have hn : ‖(s • g₁ + t • g₂) x‖ ≤ s * ‖g₁ x‖ + t * ‖g₂ x‖ := by
        simp only [Pi.add_apply, Pi.smul_apply]
        calc ‖s • g₁ x + t • g₂ x‖ ≤ ‖s • g₁ x‖ + ‖t • g₂ x‖ := norm_add_le _ _
          _ = s * ‖g₁ x‖ + t * ‖g₂ x‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg hs, Real.norm_of_nonneg ht]
      have h0 : 0 ≤ ‖(s • g₁ + t • g₂) x‖ := norm_nonneg _
      have hb : t = 1 - s := by linarith
      subst hb
      nlinarith [mul_nonneg hs ht, sq_nonneg (‖g₁ x‖ - ‖g₂ x‖), norm_nonneg (g₁ x),
        norm_nonneg (g₂ x)]
    calc ∑ x, μ x * ‖(s • g₁ + t • g₂) x‖ ^ 2
        ≤ ∑ x, μ x * (s * ‖g₁ x‖ ^ 2 + t * ‖g₂ x‖ ^ 2) :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (key x) (hμ.1 x).le
      _ = s * ∑ x, μ x * ‖g₁ x‖ ^ 2 + t * ∑ x, μ x * ‖g₂ x‖ ^ 2 := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ => ?_
          ring
      _ ≤ s * C ^ 2 + t * C ^ 2 := by gcongr
      _ = C ^ 2 := by rw [← add_mul, hst, one_mul]
  have hBcomp : IsCompact B := by
    apply Metric.isCompact_of_isClosed_isBounded
    · exact isClosed_le (by fun_prop) continuous_const
    · rw [isBounded_iff_forall_norm_le]
      refine ⟨∑ y, (C ^ 2 / μ y + 1), fun g hg => ?_⟩
      have hnn : 0 ≤ ∑ y, (C ^ 2 / μ y + 1) :=
        Finset.sum_nonneg fun y _ => by have := hμ.1 y; positivity
      rw [pi_norm_le_iff_of_nonneg hnn]
      intro x
      have hx1 : μ x * ‖g x‖ ^ 2 ≤ C ^ 2 := by
        refine le_trans ?_ hg
        exact Finset.single_le_sum (f := fun y => μ y * ‖g y‖ ^ 2)
          (fun y _ => mul_nonneg (hμ.1 y).le (sq_nonneg _)) (Finset.mem_univ x)
      have hx2 : ‖g x‖ ^ 2 ≤ C ^ 2 / μ x := by
        rw [le_div_iff₀ (hμ.1 x)]; linarith
      have hx3 : C ^ 2 / μ x + 1 ≤ ∑ y, (C ^ 2 / μ y + 1) :=
        Finset.single_le_sum (f := fun y => C ^ 2 / μ y + 1)
          (fun y _ => by have := hμ.1 y; positivity) (Finset.mem_univ x)
      nlinarith [norm_nonneg (g x)]
  have hTconv : Convex ℝ T := (hBconv.linear_image L).add (convex_closedBall 0 ε)
  have hTcomp : IsCompact T :=
    (hBcomp.image (LinearMap.continuous_of_finiteDimensional L)).add (isCompact_closedBall 0 ε)
  by_contra haT
  obtain ⟨φ, r, hφT, hφa⟩ := geometric_hahn_banach_closed_point hTconv hTcomp.isClosed haT
  -- decompose `φ`
  let α : AddChar V ℂ → ℝ := fun ψ => φ (Pi.single ψ 1)
  let β : AddChar V ℂ → ℝ := fun ψ => φ (Pi.single ψ Complex.I)
  let w : AddChar V ℂ → ℂ := fun ψ => (α ψ : ℂ) + (β ψ : ℂ) * Complex.I
  have hφ : ∀ z : AddChar V ℂ → ℂ, φ z = (∑ ψ, (starRingEnd ℂ) (w ψ) * z ψ).re := by
    intro z
    conv_lhs => rw [← Finset.univ_sum_single z]
    rw [map_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun ψ _ => ?_
    have hs : (Pi.single ψ (z ψ) : AddChar V ℂ → ℂ) =
        (z ψ).re • (Pi.single ψ (1 : ℂ) : AddChar V ℂ → ℂ) +
          (z ψ).im • (Pi.single ψ Complex.I : AddChar V ℂ → ℂ) := by
      ext ψ'
      by_cases hψ : ψ' = ψ
      · subst hψ
        simp only [Pi.single_eq_same, Pi.add_apply, Pi.smul_apply, Complex.real_smul, mul_one]
        exact (Complex.re_add_im (z ψ')).symm
      · simp [Pi.single_eq_of_ne hψ]
    rw [hs, map_add, map_smul, map_smul]
    simp only [w, smul_eq_mul, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I,
      Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im]
    ring
  -- the test function
  let u : V → ℂ := fun x => ∑ ψ : AddChar V ℂ, w ψ * ψ x
  have hφL : ∀ g, φ (L g) = (innerV μ g u).re := by
    intro g
    rw [hφ]
    congr 1
    exact sum_conj_mul_innerV μ g w
  have hφa' : φ a = (innerV ν f u).re := by
    rw [hφ]
    congr 1
    exact sum_conj_mul_innerV ν f w
  have hfour : fourierL1V u = ∑ ψ, ‖w ψ‖ := by
    unfold fourierL1V
    refine Finset.sum_congr rfl fun χ _ => ?_
    rw [fourierV_sum]
  -- upper bound for `φ a`
  have hνsum : ∀ h : V → ℂ, 0 ≤ ∑ x, ν x * ‖h x‖ ^ 2 :=
    fun h => Finset.sum_nonneg fun x _ => mul_nonneg (hν.1 x) (sq_nonneg _)
  have hμsum : ∀ h : V → ℂ, 0 ≤ ∑ x, μ x * ‖h x‖ ^ 2 :=
    fun h => Finset.sum_nonneg fun x _ => mul_nonneg (hμ.1 x).le (sq_nonneg _)
  have hA1 : (innerV ν f u).re ≤ normV ν u := by
    have e1 : (innerV ν f u).re ≤ ∑ x, ν x * ‖u x‖ := by
      refine (Complex.re_le_norm _).trans ?_
      unfold innerV
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
      rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (hν.1 x)]
      have h1 := hf x
      have h2 := hν.1 x
      have h3 := norm_nonneg (u x)
      nlinarith [mul_nonneg (mul_nonneg h2 h3) (sub_nonneg.2 h1)]
    have e2 : ∑ x, ν x * ‖u x‖ ≤ normV ν u := by
      unfold normV
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun x => Real.sqrt (ν x))
        (fun x => Real.sqrt (ν x) * ‖u x‖)
      have hsq1 : ∀ x, Real.sqrt (ν x) * (Real.sqrt (ν x) * ‖u x‖) = ν x * ‖u x‖ := by
        intro x
        rw [← mul_assoc, Real.mul_self_sqrt (hν.1 x)]
      have hsq2 : ∀ x, Real.sqrt (ν x) ^ 2 = ν x := fun x => Real.sq_sqrt (hν.1 x)
      have hsq3 : ∀ x, (Real.sqrt (ν x) * ‖u x‖) ^ 2 = ν x * ‖u x‖ ^ 2 := by
        intro x; rw [mul_pow, hsq2]
      simp only [hsq1, hsq2, hsq3, hν.2, one_mul] at hcs
      exact Real.le_sqrt_of_sq_le hcs
    linarith
  have hA2 : normV ν u ≤ C * normV μ u + ε * fourierL1V u := by
    have h1 := hmom u
    have h2 : 0 ≤ normV ν u := Real.sqrt_nonneg _
    have h3 : 0 ≤ normV μ u := Real.sqrt_nonneg _
    have h4 : 0 ≤ fourierL1V u := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hY : 0 ≤ C * normV μ u + ε * fourierL1V u := by positivity
    have h5 : normV ν u ^ 2 ≤ (C * normV μ u + ε * fourierL1V u) ^ 2 := by
      nlinarith [mul_nonneg (mul_nonneg hC.le hε.le) (mul_nonneg h3 h4)]
    exact (pow_le_pow_iff_left₀ h2 hY two_ne_zero).1 h5
  -- the witness in `T`
  set N := normV μ u with hN
  have hNsq : N ^ 2 = ∑ x, μ x * ‖u x‖ ^ 2 := Real.sq_sqrt (hμsum u)
  let gs : V → ℂ := fun x => ((C / N : ℝ) : ℂ) * u x
  let es : AddChar V ℂ → ℂ := fun ψ => ((ε / ‖w ψ‖ : ℝ) : ℂ) * w ψ
  have hgsB : gs ∈ B := by
    simp only [B, Set.mem_ofPred_eq, gs, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have : ∑ x, μ x * (|C / N| * ‖u x‖) ^ 2 = (C / N) ^ 2 * N ^ 2 := by
      rw [hNsq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [mul_pow, sq_abs]; ring
    rw [this]
    by_cases hN0 : N = 0
    · rw [hN0]; simp; positivity
    · rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hN0)]
  have hesB : es ∈ Bx := by
    simp only [Bx, Metric.mem_closedBall, dist_zero_right]
    rw [pi_norm_le_iff_of_nonneg hε.le]
    intro ψ
    simp only [es, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    by_cases hw : w ψ = 0
    · rw [hw, norm_zero, mul_zero]; exact hε.le
    · have hwpos : 0 < ‖w ψ‖ := norm_pos_iff.2 hw
      rw [abs_of_nonneg (by positivity), div_mul_cancel₀ _ hwpos.ne']
  have hmem : L gs + es ∈ T := Set.add_mem_add ⟨gs, hgsB, rfl⟩ hesB
  have hval : φ (L gs + es) = C * N + ε * ∑ ψ, ‖w ψ‖ := by
    rw [map_add, hφL, hφ]
    congr 1
    · have : innerV μ gs u = ((C / N * N ^ 2 : ℝ) : ℂ) := by
        unfold innerV
        rw [hNsq]
        push_cast
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [gs]
        rw [← Complex.mul_conj', ]
        push_cast
        ring
      rw [this, Complex.ofReal_re]
      by_cases hN0 : N = 0
      · rw [hN0]; simp
      · field_simp
    · rw [Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ψ _ => ?_
      simp only [es]
      rw [mul_left_comm, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul,
        Complex.ofReal_re]
      by_cases hw : w ψ = 0
      · rw [hw]; simp
      · have hwpos : 0 < ‖w ψ‖ := norm_pos_iff.2 hw
        field_simp
  have hlt := hφT _ hmem
  rw [hval] at hlt
  rw [hφa'] at hφa
  have : (innerV ν f u).re ≤ C * N + ε * ∑ ψ, ‖w ψ‖ := by
    rw [← hfour]; linarith
  linarith

end P2M_c05d527a

open P2M_c05d527a in
theorem solution {F V : Type*} [Field F] [Fintype F] [AddCommGroup V] [Module F V] [Fintype V]
    [DecidableEq V] (μ ν : V → ℝ) (hμ : (∀ x, 0 < μ x) ∧ ∑ x, μ x = 1)
    (hν : (∀ x, 0 ≤ ν x) ∧ ∑ x, ν x = 1) (C ε : ℝ) (hC : 0 < C) (hε : 0 < ε)
    (hmom : ∀ u : V → ℂ, normV ν u ^ 2 ≤ C ^ 2 * normV μ u ^ 2 + ε ^ 2 * fourierL1V u ^ 2)
    (f : V → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) :
    ∃ g : V → ℂ,
      (Fintype.card F = 2 → (∀ x, (f x).im = 0) → ∀ x, (g x).im = 0) ∧
      normV μ g ≤ C ∧
      ∀ ψ : AddChar V ℂ, ‖innerV ν f (fun x => ψ x) - innerV μ g (fun x => ψ x)‖ ≤ 2 * ε := by
  obtain ⟨g, hg, hgψ⟩ := P2M_c05d527a.main μ ν hμ hν C ε hC hε hmom f hf
  by_cases hreal : Fintype.card F = 2 ∧ ∀ x, (f x).im = 0
  · obtain ⟨hcard, hfre⟩ := hreal
    refine ⟨fun x => ((g x).re : ℂ), fun _ _ x => by simp, ?_, ?_⟩
    · refine le_trans ?_ hg
      unfold normV
      refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun x _ => ?_)
      refine mul_le_mul_of_nonneg_left ?_ (hμ.1 x).le
      have h1 : ‖((g x).re : ℂ)‖ ≤ ‖g x‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs]; exact Complex.abs_re_le_norm _
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    · intro ψ
      -- characters are real-valued in characteristic 2
      have h2 : (2 : F) = 0 := by
        have := FiniteField.cast_card_eq_zero F
        rw [hcard] at this
        exact_mod_cast this
      have hψre : ∀ x, (ψ x).im = 0 := by
        intro x
        have hxx : x + x = 0 := by rw [← two_smul F x, h2, zero_smul]
        have hsq : ψ x * ψ x = 1 := by
          rw [← AddChar.map_add_eq_mul, hxx, AddChar.map_zero_eq_one]
        have hc : (starRingEnd ℂ) (ψ x) = ψ x := by
          rw [← AddChar.inv_apply_eq_conj]
          exact inv_eq_of_mul_eq_one_right hsq
        exact Complex.conj_eq_iff_im.mp hc
      have hI1 : (innerV ν f (fun x => ψ x)).im = 0 := by
        unfold innerV
        rw [Complex.im_sum]
        refine Finset.sum_eq_zero fun x _ => ?_
        simp [Complex.mul_im, Complex.mul_re, hψre x, hfre x]
      have hI2 : (innerV μ (fun x => ((g x).re : ℂ)) (fun x => ψ x)).im = 0 := by
        unfold innerV
        rw [Complex.im_sum]
        refine Finset.sum_eq_zero fun x _ => ?_
        simp [Complex.mul_im, Complex.mul_re, hψre x]
      have hI3 : (innerV μ (fun x => ((g x).re : ℂ)) (fun x => ψ x)).re =
          (innerV μ g (fun x => ψ x)).re := by
        unfold innerV
        rw [Complex.re_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp [Complex.mul_im, Complex.mul_re, hψre x]
      have heq : innerV ν f (fun x => ψ x) - innerV μ (fun x => ((g x).re : ℂ)) (fun x => ψ x) =
          (((innerV ν f (fun x => ψ x) - innerV μ g (fun x => ψ x)).re : ℝ) : ℂ) := by
        apply Complex.ext
        · simp [hI3]
        · simp [hI1, hI2]
      rw [heq, Complex.norm_real, Real.norm_eq_abs]
      refine (Complex.abs_re_le_norm _).trans ((hgψ ψ).trans ?_)
      linarith
  · refine ⟨g, fun h1 h2 => absurd ⟨h1, h2⟩ hreal, hg, fun ψ => (hgψ ψ).trans (by linarith)⟩
