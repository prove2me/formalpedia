-- Prove2me | solution 1 for FatkhullinPolyak.Flow.gradient_flow_slqr_exponential
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:40:37.362139+00:00
-- url     : https://prove2.me/submissions/edeb004f-d01f-45ec-beb0-b0cb588ac396

import Theorems.hex_5e.hex_3f.Thm_FatkhullinPolyak_Flow_gradient_flow_output_feedback
import Theorems.hex_60.hex_ac.Thm_FatkhullinPolyak_Flow_lpl_sublevel_slqr
import Theorems.hex_3c.hex_e7.Thm_FatkhullinPolyak_Flow_flow_energy_identity
import Theorems.hex_ca.hex_0b.Thm_FatkhullinPolyak_Flow_slqr_grad_sq_le_two_L_gap
import Theorems.hex_3f.hex_2b.Thm_FatkhullinPolyak_Flow_slqr_quadratic_growth

open Matrix Filter Topology FatkhullinPolyak.Flow

/-- Grönwall: if `φ' = -g` on `[0,∞)` and `g ≥ 2μφ`, then `φ t ≤ φ 0 * exp(-2μ t)`. -/
theorem MainGlue_gronwall (φ g : ℝ → ℝ) (μ : ℝ)
    (hd : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt φ (-(g t)) (Set.Ici 0) t)
    (hg : ∀ t : ℝ, 0 ≤ t → 2 * μ * φ t ≤ g t) :
    ∀ t : ℝ, 0 ≤ t → φ t ≤ φ 0 * Real.exp (-(2 * μ) * t) := by
  set ψ : ℝ → ℝ := fun t => φ t * Real.exp (2 * μ * t) with hψ
  have hψd : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt ψ
      (-(g t) * Real.exp (2 * μ * t) + φ t * (Real.exp (2 * μ * t) * (2 * μ))) (Set.Ici 0) t := by
    intro t ht
    have h1 := hd t ht
    have h2 : HasDerivWithinAt (fun t => Real.exp (2 * μ * t)) (Real.exp (2 * μ * t) * (2 * μ))
        (Set.Ici 0) t := by
      have := ((hasDerivAt_id t).const_mul (2 * μ)).exp
      simpa using this.hasDerivWithinAt
    exact h1.mul h2
  have hanti : AntitoneOn ψ (Set.Ici 0) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici (0:ℝ))
    · intro t ht; exact (hψd t ht).continuousWithinAt
    · intro t ht
      exact (hψd t (interior_subset ht)).mono interior_subset
    · intro t ht
      have ht' : 0 ≤ t := interior_subset ht
      have := hg t ht'
      have he := Real.exp_pos (2 * μ * t)
      nlinarith
  intro t ht
  have h := hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  simp only [hψ, mul_zero, Real.exp_zero, mul_one] at h
  have he := Real.exp_pos (2 * μ * t)
  have hee : Real.exp (-(2 * μ) * t) * Real.exp (2 * μ * t) = 1 := by
    rw [← Real.exp_add]; ring_nf; simp
  calc φ t = φ t * Real.exp (2 * μ * t) * Real.exp (-(2 * μ) * t) := by
        rw [mul_assoc, mul_comm (Real.exp _) (Real.exp _), hee, mul_one]
    _ ≤ φ 0 * Real.exp (-(2 * μ) * t) := by
        exact mul_le_mul_of_nonneg_right h (Real.exp_pos _).le

theorem solution {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin n) (Fin n) ℝ) (hC : C = 1)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (Sig : Matrix (Fin n) (Fin n) ℝ)
    (hQ : Q.PosDef) (hR : R.PosDef) (hSig : Sig.PosDef) (hB : B ≠ 0)
    (K₀ : Matrix (Fin m) (Fin n) ℝ) (hK₀ : K₀ ∈ stabSet A B C)
    (Kstar : Matrix (Fin m) (Fin n) ℝ) (hKstar : Kstar ∈ stabSet A B C)
    (hopt : ∀ K ∈ stabSet A B C, cost A B C Q R Sig Kstar ≤ cost A B C Q R Sig K)
    (L : ℝ) (hL : 0 < L)
    (hLip : ∀ K ∈ sublevel A B C Q R Sig K₀, ∀ K' ∈ sublevel A B C Q R Sig K₀,
      frobNorm (grad A B C Q R Sig K - grad A B C Q R Sig K') ≤ L * frobNorm (K - K')) :
    (∃ K : ℝ → Matrix (Fin m) (Fin n) ℝ, IsGradFlow A B C Q R Sig K₀ K) ∧
      ∀ K : ℝ → Matrix (Fin m) (Fin n) ℝ, IsGradFlow A B C Q R Sig K₀ K →
        (∀ t : ℝ, 0 ≤ t → K t ∈ sublevel A B C Q R Sig K₀) ∧
        AntitoneOn (fun t => cost A B C Q R Sig (K t)) (Set.Ici 0) ∧
        Tendsto (fun t => frobNorm (grad A B C Q R Sig (K t))) atTop (𝓝 0) ∧
        (∀ T : ℝ, 0 < T → ∃ t ∈ Set.Icc (0 : ℝ) T,
          frobNorm (grad A B C Q R Sig (K t)) ^ 2 ≤ cost A B C Q R Sig K₀ / T) ∧
        ∀ t : ℝ, 0 ≤ t →
          frobNorm (K t - Kstar) ≤
            Real.sqrt (2 * L * (cost A B C Q R Sig K₀ - cost A B C Q R Sig Kstar)) /
                muLPL A B Q R Sig K₀ Kstar *
              Real.exp (-(muLPL A B Q R Sig K₀ Kstar) * t) := by
  have hrank : C.rank = n := by subst hC; simpa using (Matrix.rank_one (R := ℝ) (n := Fin n))
  obtain ⟨hex, hall⟩ := gradient_flow_output_feedback A B C Q R Sig hQ hR hSig hrank hB K₀ hK₀
  obtain ⟨hmu, hlpl⟩ := lpl_sublevel_slqr A B C hC Q R Sig hQ hR hSig hB K₀ hK₀ Kstar hKstar hopt
  have hdesc := slqr_grad_sq_le_two_L_gap A B C hC Q R Sig hQ hR hSig hB K₀ hK₀ Kstar hKstar hopt
    L hL hLip
  have hqg := slqr_quadratic_growth A B C hC Q R Sig hQ hR hSig hB K₀ hK₀ Kstar hKstar hopt
  refine ⟨hex, fun K hK => ?_⟩
  obtain ⟨hinv, hanti, htend, hmin⟩ := hall K hK
  refine ⟨hinv, hanti, htend, hmin, ?_⟩
  set μ := muLPL A B Q R Sig K₀ Kstar with hμ
  set fs := cost A B C Q R Sig Kstar with hfs
  set φ : ℝ → ℝ := fun t => cost A B C Q R Sig (K t) - fs with hφ
  have hK0 : K 0 = K₀ := hK.1
  have hK₀S : K₀ ∈ sublevel A B C Q R Sig K₀ := ⟨hK₀, le_rfl⟩
  have henergy := flow_energy_identity A B C Q R Sig hQ hR hSig K₀ K hK
  have hgr := MainGlue_gronwall φ (fun t => frobNorm (grad A B C Q R Sig (K t)) ^ 2) μ
    (fun t ht => by
      have := (henergy t ht).sub_const fs
      simpa [hφ] using this)
    (fun t ht => by
      have := hlpl (K t) (hinv t ht)
      simp only [hφ]; linarith)
  have hφ0 : φ 0 = cost A B C Q R Sig K₀ - fs := by simp [hφ, hK0]
  have hφ0nn : 0 ≤ φ 0 := by rw [hφ0]; exact sub_nonneg.mpr (hopt K₀ hK₀)
  -- μ ≤ L in the weak form μ * φ 0 ≤ L * φ 0
  have hmuL : μ * φ 0 ≤ L * φ 0 := by
    have h1 := hlpl K₀ hK₀S
    have h2 := hdesc K₀ hK₀S
    rw [hφ0]; linarith
  intro t ht
  have hqgt := hqg (K t) (hinv t ht)
  have hgrt := hgr t ht
  set X := frobNorm (K t - Kstar) with hX
  have hXnn : 0 ≤ X := Real.sqrt_nonneg _
  set e := Real.exp (-(μ) * t) with he
  have hepos : 0 < e := Real.exp_pos _
  have he2 : Real.exp (-(2 * μ) * t) = e ^ 2 := by
    rw [he, sq, ← Real.exp_add]; ring_nf
  rw [he2] at hgrt
  -- μ X² ≤ 2 φ t ≤ 2 φ0 e²
  have h1 : μ * X ^ 2 ≤ 2 * (φ 0 * e ^ 2) := by
    have : μ * X ^ 2 ≤ 2 * φ t := by simpa [hφ] using hqgt
    linarith
  -- μ² X² ≤ 2 L φ0 e²
  have h2 : (μ * X) ^ 2 ≤ (2 * L * φ 0) * e ^ 2 := by
    have := mul_le_mul_of_nonneg_left h1 hmu.le
    have h3 : μ * (2 * (φ 0 * e ^ 2)) ≤ 2 * L * φ 0 * e ^ 2 := by
      have := mul_le_mul_of_nonneg_right hmuL (by positivity : (0:ℝ) ≤ 2 * e ^ 2)
      nlinarith
    nlinarith
  have h4 : μ * X ≤ Real.sqrt (2 * L * φ 0) * e := by
    rw [← Real.sqrt_sq (by positivity : (0:ℝ) ≤ μ * X), ← Real.sqrt_sq hepos.le,
      ← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt h2
  rw [hφ0] at h4
  rw [div_mul_eq_mul_div, le_div_iff₀ hmu]
  linarith
