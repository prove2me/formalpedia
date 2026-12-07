-- Prove2me | solution 1 for FiniteEnergyPlane.exists_mobius_normalization
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-06T18:26:51.53773+00:00
-- url     : https://prove2.me/submissions/a1d64440-34b7-4cf8-92ad-d6136e993f19

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Theorems.hex_a6.hex_5a.Thm_FiniteEnergyPlane_exists_zero_of_approximatesLinearOn_closedBall
import Theorems.hex_98.hex_ae.Thm_FiniteEnergyPlane_mobius_mem_closedBall
import Theorems.hex_e7.hex_3d.Thm_FiniteEnergyPlane_contDiffAt_mobius_family
import Theorems.hex_a2.hex_ff.Thm_FiniteEnergyPlane_fderiv_mobius_family_zero
import Theorems.hex_84.hex_1c.Thm_FiniteEnergyPlane_comp_family_C1_estimates
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.Topology.Algebra.Module.FiniteDimension



/-! Sketch of `exists_mobius_normalization` over five published children. -/
namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem exists_mobius_normalization_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : ℂ → E) (hu : ContDiffOn ℝ 2 u (closedBall 0 1)) (ℓ : Fin 3 → (ℂ → E) →ₗ[ℝ] ℝ) (C : ℝ)
    (hℓ : ∀ i (f : ℂ → E) (b : ℝ), (∀ z ∈ closedBall (0 : ℂ) 1, ‖f z‖ ≤ b) → |ℓ i f| ≤ C * b)
    (hdet : (Matrix.of fun i j : Fin 3 => ℓ i (fun z => fderivWithin ℝ u (closedBall 0 1) z
      (![fun z => 1 - z ^ 2, fun z => Complex.I * (1 + z ^ 2), fun z => Complex.I * z] j z))).det ≠ 0)
    (η : ℝ) (hη : 0 < η) (hη1 : η < 1) :
    ∃ (δ : ℝ) (a : (ℂ → E) → ℂ) (α : (ℂ → E) → ℝ), 0 < δ ∧
      (∀ w : ℂ → E, ContDiffOn ℝ 1 w (closedBall 0 1) →
        (∀ z ∈ closedBall (0 : ℂ) 1, ‖w z - u z‖ ≤ δ ∧
          ‖fderivWithin ℝ w (closedBall 0 1) z - fderivWithin ℝ u (closedBall 0 1) z‖ ≤ δ) →
        ‖a w‖ < η ∧ |α w| < η ∧
        (∀ i, ℓ i (fun z => w (Complex.exp (α w * Complex.I) *
          ((z - a w) / (1 - (starRingEnd ℂ) (a w) * z)))) = ℓ i u) ∧
        (∀ z ∈ closedBall (0 : ℂ) 1,
          ‖w (Complex.exp (α w * Complex.I) * ((z - a w) / (1 - (starRingEnd ℂ) (a w) * z))) -
              u z‖ ≤ η ∧
            ‖fderivWithin ℝ (fun z => w (Complex.exp (α w * Complex.I) *
                ((z - a w) / (1 - (starRingEnd ℂ) (a w) * z)))) (closedBall 0 1) z -
              fderivWithin ℝ u (closedBall 0 1) z‖ ≤ η) ∧
        ∀ ε > 0, ∃ σ > 0, ∀ w' : ℂ → E, ContDiffOn ℝ 1 w' (closedBall 0 1) →
          (∀ z ∈ closedBall (0 : ℂ) 1, ‖w' z - u z‖ ≤ δ ∧
            ‖fderivWithin ℝ w' (closedBall 0 1) z - fderivWithin ℝ u (closedBall 0 1) z‖ ≤ δ) →
          (∀ z ∈ closedBall (0 : ℂ) 1, ‖w' z - w z‖ ≤ σ ∧
            ‖fderivWithin ℝ w' (closedBall 0 1) z - fderivWithin ℝ w (closedBall 0 1) z‖ ≤ σ) →
          ∀ z ∈ closedBall (0 : ℂ) 1,
            ‖w' (Complex.exp (α w' * Complex.I) * ((z - a w') / (1 - (starRingEnd ℂ) (a w') * z))) -
              w (Complex.exp (α w * Complex.I) * ((z - a w) / (1 - (starRingEnd ℂ) (a w) * z)))‖ ≤
              ε) := by
  classical
  set D := closedBall (0 : ℂ) 1 with hD
  set Ψ : (Fin 3 → ℝ) → ℂ → ℂ := fun p z => Complex.exp ((p 2 : ℂ) * Complex.I) *
      ((z - ((p 0 : ℂ) + (p 1 : ℂ) * Complex.I)) /
        (1 - (starRingEnd ℂ) ((p 0 : ℂ) + (p 1 : ℂ) * Complex.I) * z)) with hΨdef
  have hΨ0 : ∀ z, Ψ 0 z = z := fun z => by simp [hΨdef]
  have hap : ∀ p : Fin 3 → ℝ, ‖((p 0 : ℂ) + (p 1 : ℂ) * Complex.I)‖ ≤ 2 * ‖p‖ := by
    intro p
    calc _ ≤ ‖(p 0 : ℂ)‖ + ‖(p 1 : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = ‖p 0‖ + ‖p 1‖ := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real]
      _ ≤ ‖p‖ + ‖p‖ := add_le_add (norm_le_pi_norm p 0) (norm_le_pi_norm p 1)
      _ = 2 * ‖p‖ := by ring
  have hmaps : ∀ p : Fin 3 → ℝ, ‖p‖ ≤ 1 / 4 → ∀ z ∈ D, Ψ p z ∈ D := fun p hp z hz =>
    (mobius_mem_closedBall _ (by linarith [hap p]) _ z hz).2
  have hΨs : ∀ x : (Fin 3 → ℝ) × ℂ, ‖x.1‖ ≤ 1 / 4 → ‖x.2‖ ≤ 1 →
      ContDiffAt ℝ 1 (fun x : (Fin 3 → ℝ) × ℂ => Ψ x.1 x.2) x := fun x h1 h2 =>
    contDiffAt_mobius_family 1 x (by linarith) h2
  have hu1 : ContDiffOn ℝ 1 u D := hu.of_le (by norm_num)
  have hC : 0 ≤ C := by
    have := hℓ 0 0 1 (fun z _ => by simp)
    simpa using this
  have hℓv : ∀ (f : ℂ → E) (b : ℝ), 0 ≤ b → (∀ z ∈ D, ‖f z‖ ≤ b) →
      ‖(fun i => ℓ i f : Fin 3 → ℝ)‖ ≤ C * b := fun f b hb hf =>
    (pi_norm_le_iff_of_nonneg (mul_nonneg hC hb)).2 fun i => by
      rw [Real.norm_eq_abs]; exact hℓ i f b hf
  have hℓcongr : ∀ i (f g : ℂ → E), (∀ z ∈ D, f z = g z) → ℓ i f = ℓ i g := by
    intro i f g h
    have := hℓ i (f - g) 0 (fun z hz => by simp [h z hz])
    rw [mul_zero, map_sub] at this
    have := abs_nonpos_iff.1 this
    linarith
  -- the linearization
  set Du := fderivWithin ℝ u D with hDu
  set fd : ℂ → (Fin 3 → ℝ) →L[ℝ] ℂ := fun z => fderiv ℝ (fun p => Ψ p z) 0 with hfddef
  have hfd : ∀ z ∈ D, ∀ h : Fin 3 → ℝ, fd z h =
      -(h 0 : ℂ) * (1 - z ^ 2) - (h 1 : ℂ) * (Complex.I * (1 + z ^ 2)) +
        (h 2 : ℂ) * (Complex.I * z) := fun z hz h =>
    fderiv_mobius_family_zero z (by simpa [hD, mem_closedBall, dist_zero_right] using hz) h
  set Lz : (Fin 3 → ℝ) →ₗ[ℝ] (ℂ → E) :=
    LinearMap.pi fun z => (((Du z).comp (fd z) : (Fin 3 → ℝ) →L[ℝ] E) : (Fin 3 → ℝ) →ₗ[ℝ] E)
    with hLz
  set M₀ : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) := LinearMap.pi fun i => (ℓ i).comp Lz with hM₀def
  have hM₀ : ∀ h i, M₀ h i = ℓ i (fun z => Du z (fd z h)) := fun h i => rfl
  set A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j : Fin 3 => ℓ i (fun z => fderivWithin ℝ u
      (closedBall 0 1) z (![fun z => 1 - z ^ 2, fun z => Complex.I * (1 + z ^ 2),
        fun z => Complex.I * z] j z)) with hAdef
  have hM₀A : ∀ h, M₀ h = A.mulVec ![-(h 0), -(h 1), h 2] := by
    intro h; funext i
    rw [hM₀]
    rw [hℓcongr i _ ((-(h 0)) • (fun z => Du z (1 - z ^ 2)) +
        (-(h 1)) • (fun z => Du z (Complex.I * (1 + z ^ 2))) +
        (h 2) • (fun z => Du z (Complex.I * z))) (fun z hz => by
      have e : -(h 0 : ℂ) * (1 - z ^ 2) - (h 1 : ℂ) * (Complex.I * (1 + z ^ 2)) +
          (h 2 : ℂ) * (Complex.I * z) = (-(h 0)) • (1 - z ^ 2) +
          (-(h 1)) • (Complex.I * (1 + z ^ 2)) + (h 2) • (Complex.I * z) := by
        simp only [Complex.real_smul, Complex.ofReal_neg]; ring
      rw [hfd z hz h, e, map_add, map_add, map_smul, map_smul, map_smul]
      rfl)]
    rw [map_add, map_add, map_smul, map_smul, map_smul]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hAdef, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, smul_eq_mul, Matrix.cons_val]
    ring
  have hinj : Function.Injective M₀ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro h hh
    rw [hM₀A] at hh
    have hz := Matrix.eq_zero_of_mulVec_eq_zero hdet hh
    have e0 := congrFun hz 0
    have e1 := congrFun hz 1
    have e2 := congrFun hz 2
    simp at e0 e1 e2
    funext k; fin_cases k <;> simp [e0, e1, e2]
  set M : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ) :=
    (LinearEquiv.ofInjectiveEndo M₀ hinj).toContinuousLinearEquiv with hMdef
  have hMapp : ∀ h, M h = M₀ h := fun h => rfl
  set N := ‖(M.symm : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ))‖₊ with hNdef
  have hNpos : 0 < N := by
    rw [pos_iff_ne_zero]
    intro h0
    have h1 : (M.symm : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) = 0 := by
      rw [← nnnorm_eq_zero]; exact h0
    have h2 := congrArg (fun T : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) => M (T 1)) h1
    simp at h2
  set c : ℝ≥0 := N⁻¹ / 2 with hcdef
  have hNinv : 0 < N⁻¹ := inv_pos.2 hNpos
  have hc : c < N⁻¹ := NNReal.half_lt_self hNinv.ne'
  set ν : ℝ := ((N⁻¹ : ℝ≥0) : ℝ) with hνdef
  have hν : 0 < ν := by simpa [hνdef] using hNinv
  have hcν : (c : ℝ) = ν / 2 := by simp [hcdef, hνdef]
  -- the composition estimates
  set ε' := min ((c : ℝ) / (C + 1)) η with hε'def
  have hε' : 0 < ε' := lt_min (div_pos (by rw [hcν]; positivity) (by linarith)) hη
  have hCε' : C * ε' ≤ c := by
    calc C * ε' ≤ C * ((c : ℝ) / (C + 1)) := mul_le_mul_of_nonneg_left (min_le_left _ _) hC
      _ ≤ c := by
        rw [mul_div_assoc', div_le_iff₀ (by linarith)]
        nlinarith [NNReal.coe_nonneg c]
  obtain ⟨r₀, hr₀, hr₀ρ, δ₀, hδ₀, L₀, hcomp⟩ :=
    comp_family_C1_estimates Ψ (1 / 4) (by norm_num) hΨs hΨ0 hmaps u hu1 ε' hε'
  set r := min r₀ (η / 4) with hrdef
  have hr : 0 < r := lt_min hr₀ (by positivity)
  set δ := min δ₀ ((ν / 2) * r / (C + 1)) with hδdef
  have hδ : 0 < δ := lt_min hδ₀ (by positivity)
  set G : (ℂ → E) → (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun w p i => ℓ i (fun z => w (Ψ p z)) - ℓ i u
    with hGdef
  set pw : (ℂ → E) → (Fin 3 → ℝ) := fun w =>
    if h : ∃ p ∈ closedBall (0 : Fin 3 → ℝ) r, G w p = 0 then h.choose else 0 with hpwdef
  set K : ℝ := ((N⁻¹ - c : ℝ≥0) : ℝ)⁻¹ with hKdef
  have hK : 0 ≤ K := inv_nonneg.2 (NNReal.coe_nonneg _)
  have hball : ∀ p ∈ closedBall (0 : Fin 3 → ℝ) r, p ∈ closedBall (0 : Fin 3 → ℝ) r₀ :=
    fun p hp => closedBall_subset_closedBall (min_le_left _ _) hp
  have hnr : ∀ p ∈ closedBall (0 : Fin 3 → ℝ) r, ‖p‖ ≤ r := fun p hp => by
    simpa [mem_closedBall, dist_zero_right] using hp
  have hwu0 : ∀ w : ℂ → E, (∀ z ∈ D, ‖w z - u z‖ ≤ δ ∧
      ‖fderivWithin ℝ w D z - fderivWithin ℝ u D z‖ ≤ δ) →
      (∀ z ∈ D, ‖w z - u z‖ ≤ δ₀ ∧ ‖fderivWithin ℝ w D z - fderivWithin ℝ u D z‖ ≤ δ₀) :=
    fun w h z hz => ⟨(h z hz).1.trans (min_le_left _ _), (h z hz).2.trans (min_le_left _ _)⟩
  have key : ∀ w : ℂ → E, ContDiffOn ℝ 1 w D → (∀ z ∈ D, ‖w z - u z‖ ≤ δ ∧
      ‖fderivWithin ℝ w D z - fderivWithin ℝ u D z‖ ≤ δ) →
      pw w ∈ closedBall (0 : Fin 3 → ℝ) r ∧ G w (pw w) = 0 ∧
        ∀ q ∈ closedBall (0 : Fin 3 → ℝ) r, ‖q - pw w‖ ≤ K * ‖G w q‖ := by
    intro w hw hwu
    have happrox : ApproximatesLinearOn (G w) (M : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ))
        (closedBall 0 r) c := by
      intro p hp q hq
      have hb : ∀ z ∈ D, ‖w (Ψ p z) - w (Ψ q z) - Du z (fd z (p - q))‖ ≤ ε' * ‖p - q‖ :=
        fun z hz => ((hcomp w hw (hwu0 w hwu) p (hball p hp)).2 q (hball q hq) z hz).1
      have e : G w p - G w q - (M : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) (p - q) =
          fun i => ℓ i (fun z => w (Ψ p z) - w (Ψ q z) - Du z (fd z (p - q))) := by
        funext i
        show (ℓ i (fun z => w (Ψ p z)) - ℓ i u) - (ℓ i (fun z => w (Ψ q z)) - ℓ i u) -
          M₀ (p - q) i = _
        rw [hM₀, show (fun z => w (Ψ p z) - w (Ψ q z) - Du z (fd z (p - q))) =
          ((fun z => w (Ψ p z)) - (fun z => w (Ψ q z))) - (fun z => Du z (fd z (p - q))) from rfl,
          LinearMap.map_sub (ℓ i) ((fun z => w (Ψ p z)) - (fun z => w (Ψ q z)))
            (fun z => Du z (fd z (p - q))),
          LinearMap.map_sub (ℓ i) (fun z => w (Ψ p z)) (fun z => w (Ψ q z))]
        ring
      rw [e]
      calc _ ≤ C * (ε' * ‖p - q‖) := hℓv _ _ (by positivity) hb
        _ = (C * ε') * ‖p - q‖ := by ring
        _ ≤ c * ‖p - q‖ := mul_le_mul_of_nonneg_right hCε' (norm_nonneg _)
    have h0 : ‖G w 0‖ ≤ (((N⁻¹ : ℝ≥0) : ℝ) - c) * r := by
      have e : G w 0 = fun i => ℓ i (w - u) := by
        funext i
        simp only [hGdef, hΨ0, map_sub]
      rw [e]
      calc _ ≤ C * δ := hℓv _ _ hδ.le (fun z hz => (hwu z hz).1)
        _ ≤ C * ((ν / 2) * r / (C + 1)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hC
        _ ≤ (ν / 2) * r := by
          rw [mul_div_assoc', div_le_iff₀ (by linarith)]
          nlinarith [mul_pos hν hr]
        _ = (((N⁻¹ : ℝ≥0) : ℝ) - c) * r := by rw [hcν, ← hνdef]; ring
    obtain ⟨p, hp, hGp, hstab⟩ :=
      exists_zero_of_approximatesLinearOn_closedBall M c hc (G w) r hr.le happrox h0
    have hex : ∃ p ∈ closedBall (0 : Fin 3 → ℝ) r, G w p = 0 := ⟨p, hp, hGp⟩
    have hpw : pw w = hex.choose := dif_pos hex
    obtain ⟨hm, hz⟩ := hex.choose_spec
    have heq : hex.choose = p := by
      have := hstab _ hm
      rw [hz, norm_zero, mul_zero] at this
      exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
    rw [hpw, heq]
    exact ⟨hp, hGp, hstab⟩
  refine ⟨δ, fun w => (pw w 0 : ℂ) + (pw w 1 : ℂ) * Complex.I, fun w => pw w 2, hδ, ?_⟩
  intro w hw hwu
  obtain ⟨hpm, hpz, -⟩ := key w hw hwu
  have hpn := hnr _ hpm
  have hrη : r ≤ η / 4 := min_le_right _ _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · calc _ ≤ 2 * ‖pw w‖ := hap _
      _ < η := by linarith
  · calc |pw w 2| = ‖pw w 2‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖pw w‖ := norm_le_pi_norm _ 2
      _ < η := by linarith
  · intro i
    have := congrFun hpz i
    simp only [hGdef, Pi.zero_apply, sub_eq_zero] at this
    exact this
  · intro z hz
    have h := (hcomp w hw (hwu0 w hwu) _ (hball _ hpm)).1 z hz
    exact ⟨h.1.trans (min_le_right _ _), h.2.trans (min_le_right _ _)⟩
  · intro ε₀ hε₀
    set Lp := max L₀ 0 with hLp
    have hLpn : 0 ≤ Lp := le_max_right _ _
    set σ := ε₀ / (1 + Lp * K * C) with hσdef
    have hden : 0 < 1 + Lp * K * C := by positivity
    have hσ : 0 < σ := div_pos hε₀ hden
    refine ⟨σ, hσ, fun w' hw' hw'u hσw z hz => ?_⟩
    obtain ⟨hp'm, -, hstab'⟩ := key w' hw' hw'u
    have hpp0 := hball _ hpm
    have hp'0 := hball _ hp'm
    have hpr0 : ‖pw w‖ ≤ 1 / 4 := hpn.trans ((min_le_left _ _).trans hr₀ρ)
    have hG' : ‖G w' (pw w)‖ ≤ C * σ := by
      have e : G w' (pw w) = fun i => ℓ i (fun z => w' (Ψ (pw w) z) - w (Ψ (pw w) z)) := by
        funext i
        have hi := congrFun hpz i
        simp only [hGdef, Pi.zero_apply] at hi
        rw [show (fun z => w' (Ψ (pw w) z) - w (Ψ (pw w) z)) =
          (fun z => w' (Ψ (pw w) z)) - (fun z => w (Ψ (pw w) z)) from rfl, map_sub]
        simp only [hGdef]
        linarith
      rw [e]
      exact hℓv _ _ hσ.le fun z hz => (hσw _ (hmaps _ hpr0 z hz)).1
    have hpp : ‖pw w - pw w'‖ ≤ K * (C * σ) :=
      (hstab' _ hpm).trans (mul_le_mul_of_nonneg_left hG' hK)
    have hL := ((hcomp w hw (hwu0 w hwu) _ hp'0).2 _ hpp0 z hz).2
    have hp'r0 : ‖pw w'‖ ≤ 1 / 4 := (hnr _ hp'm).trans ((min_le_left _ _).trans hr₀ρ)
    have h1 := (hσw _ (hmaps _ hp'r0 z hz)).1
    show ‖w' (Ψ (pw w') z) - w (Ψ (pw w) z)‖ ≤ ε₀
    calc ‖w' (Ψ (pw w') z) - w (Ψ (pw w) z)‖
        = ‖(w' (Ψ (pw w') z) - w (Ψ (pw w') z)) + (w (Ψ (pw w') z) - w (Ψ (pw w) z))‖ := by
          congr 1; abel
      _ ≤ σ + L₀ * ‖pw w' - pw w‖ := (norm_add_le _ _).trans (add_le_add h1 hL)
      _ ≤ σ + Lp * (K * (C * σ)) := by
          refine add_le_add le_rfl ?_
          calc L₀ * ‖pw w' - pw w‖ ≤ Lp * ‖pw w' - pw w‖ :=
                mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
            _ ≤ Lp * (K * (C * σ)) := by rw [norm_sub_rev]; gcongr
      _ = σ * (1 + Lp * K * C) := by ring
      _ = ε₀ := by rw [hσdef]; field_simp

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : ℂ → E) (hu : ContDiffOn ℝ 2 u (closedBall 0 1)) (ℓ : Fin 3 → (ℂ → E) →ₗ[ℝ] ℝ) (C : ℝ)
    (hℓ : ∀ i (f : ℂ → E) (b : ℝ), (∀ z ∈ closedBall (0 : ℂ) 1, ‖f z‖ ≤ b) → |ℓ i f| ≤ C * b)
    (hdet : (Matrix.of fun i j : Fin 3 => ℓ i (fun z => fderivWithin ℝ u (closedBall 0 1) z
      (![fun z => 1 - z ^ 2, fun z => Complex.I * (1 + z ^ 2), fun z => Complex.I * z] j z))).det ≠ 0)
    (η : ℝ) (hη : 0 < η) (hη1 : η < 1) :
    ∃ (δ : ℝ) (a : (ℂ → E) → ℂ) (α : (ℂ → E) → ℝ), 0 < δ ∧
      (∀ w : ℂ → E, ContDiffOn ℝ 1 w (closedBall 0 1) →
        (∀ z ∈ closedBall (0 : ℂ) 1, ‖w z - u z‖ ≤ δ ∧
          ‖fderivWithin ℝ w (closedBall 0 1) z - fderivWithin ℝ u (closedBall 0 1) z‖ ≤ δ) →
        ‖a w‖ < η ∧ |α w| < η ∧
        (∀ i, ℓ i (fun z => w (Complex.exp (α w * Complex.I) *
          ((z - a w) / (1 - (starRingEnd ℂ) (a w) * z)))) = ℓ i u) ∧
        (∀ z ∈ closedBall (0 : ℂ) 1,
          ‖w (Complex.exp (α w * Complex.I) * ((z - a w) / (1 - (starRingEnd ℂ) (a w) * z))) -
              u z‖ ≤ η ∧
            ‖fderivWithin ℝ (fun z => w (Complex.exp (α w * Complex.I) *
                ((z - a w) / (1 - (starRingEnd ℂ) (a w) * z)))) (closedBall 0 1) z -
              fderivWithin ℝ u (closedBall 0 1) z‖ ≤ η) ∧
        ∀ ε > 0, ∃ σ > 0, ∀ w' : ℂ → E, ContDiffOn ℝ 1 w' (closedBall 0 1) →
          (∀ z ∈ closedBall (0 : ℂ) 1, ‖w' z - u z‖ ≤ δ ∧
            ‖fderivWithin ℝ w' (closedBall 0 1) z - fderivWithin ℝ u (closedBall 0 1) z‖ ≤ δ) →
          (∀ z ∈ closedBall (0 : ℂ) 1, ‖w' z - w z‖ ≤ σ ∧
            ‖fderivWithin ℝ w' (closedBall 0 1) z - fderivWithin ℝ w (closedBall 0 1) z‖ ≤ σ) →
          ∀ z ∈ closedBall (0 : ℂ) 1,
            ‖w' (Complex.exp (α w' * Complex.I) * ((z - a w') / (1 - (starRingEnd ℂ) (a w') * z))) -
              w (Complex.exp (α w * Complex.I) * ((z - a w) / (1 - (starRingEnd ℂ) (a w) * z)))‖ ≤
              ε) :=
  exists_mobius_normalization_aux u hu ℓ C hℓ hdet η hη hη1
