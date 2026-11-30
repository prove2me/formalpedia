-- Prove2me | solution 1 for hasDerivWithinAt_eigenvalues
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:17:40.690129+00:00
-- url     : https://prove2.me/submissions/485379ba-3cd8-4999-ab64-24dd295a25a3

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_9e.hex_06.Thm_le_eigenvalues_of_subspace
public import Theorems.hex_86.hex_c3.Thm_eigenvalues_le_of_subspace
public import Theorems.hex_ea.hex_ff.Thm_finrank_obSpan
public import Theorems.hex_5e.hex_61.Thm_inner_eq_zero_of_mem_obSpan
public import Theorems.hex_a7.hex_eb.Thm_exists_gap
public import Theorems.hex_9a.hex_81.Thm_quad_lower
public import Theorems.hex_ef.hex_c6.Thm_quad_upper

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Module Filter Topology Set
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
variable {n : ℕ}
theorem _root_.solution {T : ℝ → F →L[ℂ] F}
    (hT : ∀ t, (T t : F →ₗ[ℂ] F).IsSymmetric) {D : F →L[ℂ] F} {t₀ : ℝ}
    (hder : HasDerivWithinAt T D (Ici t₀) t₀) (hn : finrank ℂ F = n)
    (u : OrthonormalBasis (Fin n) ℂ F)
    (hu1 : ∀ k, T t₀ (u k) = ((hT t₀).eigenvalues hn k : ℂ) • u k)
    (hu2 : ∀ j k, (hT t₀).eigenvalues hn j = (hT t₀).eigenvalues hn k → j ≠ k →
      ⟪u j, D (u k)⟫_ℂ = 0)
    (hu3 : ∀ j k, (hT t₀).eigenvalues hn j = (hT t₀).eigenvalues hn k → j ≤ k →
      RCLike.re ⟪u k, D (u k)⟫_ℂ ≤ RCLike.re ⟪u j, D (u j)⟫_ℂ) (k : Fin n) :
    HasDerivWithinAt (fun t => (hT t).eigenvalues hn k) (RCLike.re ⟪u k, D (u k)⟫_ℂ)
      (Ici t₀) t₀ := by
  classical
  set ν := (hT t₀).eigenvalues hn with hν
  set dk := RCLike.re ⟪u k, D (u k)⟫_ℂ
  obtain ⟨g, hg, hgap⟩ := exists_gap ν
  set M := |dk| + 3 * ‖D‖
  rw [hasDerivWithinAt_iff_isLittleO]
  refine Asymptotics.IsLittleO.of_bound fun ε hε => ?_
  have hb := (hasDerivWithinAt_iff_isLittleO.mp hder).bound (half_pos hε)
  set η : ℝ := 2 * g * ε / (M ^ 2 + 1)
  have hη : 0 < η := by positivity
  have hnear : ∀ᶠ t in 𝓝[Ici t₀] t₀, t - t₀ < η := by
    have : ∀ᶠ t in 𝓝 t₀, t - t₀ < η := by
      have := (continuous_sub_right t₀).tendsto t₀
      simp only [sub_self] at this
      exact this (Iio_mem_nhds hη)
    exact nhdsWithin_le_nhds this
  filter_upwards [hb, hnear, self_mem_nhdsWithin] with t ht htη ht₀
  have hh : 0 ≤ t - t₀ := sub_nonneg.mpr ht₀
  set h := t - t₀
  set R := T t - T t₀ - h • D
  have hR : ‖R‖ ≤ ε / 2 * h := by
    have := ht; rw [Real.norm_eq_abs, abs_of_nonneg hh] at this; exact this
  have hTt : T t = T t₀ + (h : ℂ) • D + R := by
    simp only [R]; rw [← Complex.coe_smul]; abel
  have hquad : h ^ 2 * M ^ 2 / (4 * g) ≤ ε / 2 * h := by
    have h1 : h * M ^ 2 ≤ 2 * g * ε := by
      have : h * (M ^ 2 + 1) ≤ 2 * g * ε := by
        have := htη.le
        rwa [le_div_iff₀ (by positivity)] at this
      nlinarith [sq_nonneg M]
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hsym := hT t₀
  -- lower bound
  have hlow : ν k + h * dk - ε / 2 * h - h ^ 2 * M ^ 2 / (4 * g) ≤
      (hT t).eigenvalues hn k := by
    refine le_eigenvalues_of_subspace (hT t) hn k (obSpan u (Finset.Iic k))
      (by rw [finrank_obSpan, Fin.card_Iic]; omega) _ fun x hx => ?_
    have := quad_lower hsym u ν hu1 ((Finset.Iic k).filter fun j => ν j = ν k)
      (dk := dk) hg hh hR (fun j hj => (Finset.mem_filter.mp hj).2)
      (fun i hi j hj hij => hu2 i j (by rw [(Finset.mem_filter.mp hi).2,
        (Finset.mem_filter.mp hj).2]) hij)
      (fun j hj => hu3 j k (Finset.mem_filter.mp hj).2
        (Finset.mem_Iic.mp (Finset.mem_filter.mp hj).1)) x
      (fun j hj hc => by
        have hjk : j ≤ k := by
          by_contra hjk
          exact hc (inner_eq_zero_of_mem_obSpan u _ hx (by simpa using hjk))
        have hne : ν j ≠ ν k := fun he => hj (by simp [hjk, he])
        have h1 := (hT t₀).eigenvalues_antitone hn hjk
        have h2 := hgap j k hne
        rw [abs_of_pos (lt_of_le_of_ne h1 (Ne.symm hne) |> sub_pos.mpr)] at h2
        linarith)
    rw [← hTt] at this
    exact this
  -- upper bound
  have hup : (hT t).eigenvalues hn k ≤
      ν k + h * dk + ε / 2 * h + h ^ 2 * M ^ 2 / (4 * g) := by
    refine eigenvalues_le_of_subspace (hT t) hn k (obSpan u (Finset.Ici k))
      (by rw [finrank_obSpan, Fin.card_Ici]) _ fun x hx => ?_
    have := quad_upper hsym u ν hu1 ((Finset.Ici k).filter fun j => ν j = ν k)
      (dk := dk) hg hh hR (fun j hj => (Finset.mem_filter.mp hj).2)
      (fun i hi j hj hij => hu2 i j (by rw [(Finset.mem_filter.mp hi).2,
        (Finset.mem_filter.mp hj).2]) hij)
      (fun j hj => hu3 k j (Finset.mem_filter.mp hj).2.symm
        (Finset.mem_Ici.mp (Finset.mem_filter.mp hj).1)) x
      (fun j hj hc => by
        have hjk : k ≤ j := by
          by_contra hjk
          exact hc (inner_eq_zero_of_mem_obSpan u _ hx (by simpa using hjk))
        have hne : ν j ≠ ν k := fun he => hj (by simp [hjk, he])
        have h1 := (hT t₀).eigenvalues_antitone hn hjk
        have h2 := hgap j k hne
        rw [abs_of_neg (lt_of_le_of_ne h1 hne |> sub_neg.mpr)] at h2
        linarith)
    rw [← hTt] at this
    exact this
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hh, smul_eq_mul, abs_le]
  constructor <;> nlinarith
