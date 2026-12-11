-- Prove2me | solution 1 for NonuniformKuramoto.CondI.enters_cohesive_arc
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-10T21:55:12.132553+00:00
-- url     : https://prove2.me/submissions/7a59b67f-d0f4-4fe3-817d-e508581923ac

import Mathlib
import Definitions.hex_d2.hex_d0.Def_NonuniformKuramoto_CondI_Model
import Definitions.hex_0f.hex_2c.Def_NonuniformKuramoto_CondI_Constants
import Theorems.hex_d3.hex_b5.Thm_NonuniformKuramoto_CondI_theorem_V_3
namespace NonuniformKuramoto.CondI

theorem enters_cohesive_arc {n : ℕ} (hn : 2 ≤ n) (D ω : Fin n → ℝ) (P ϕ : Fin n → Fin n → ℝ)
    (hD : ∀ i, 0 < D i) (hPsymm : ∀ i j, P i j = P j i)
    (hP : ∀ i j, i ≠ j → 0 < P i j) (hPii : ∀ i, P i i = 0) (hϕii : ∀ i, ϕ i i = 0)
    (hϕ : ∀ i j, i ≠ j → 0 ≤ ϕ i j ∧ ϕ i j < Real.pi / 2)
    (h26 : GammaCrit D ω P ϕ < GammaMin D P ϕ)
    (θ : ℝ → Fin n → ℝ) (hθ : IsSolution D ω P ϕ θ) (h0 : ArcOpen (gammaMax D ω P ϕ) (θ 0)) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ t : ℝ, T ≤ t → ArcClosed (Real.pi / 2 - phiMax ϕ) (θ t) := by
  -- infrastructure
  have hneU : (Finset.univ : Finset (Fin n)).Nonempty := by
    rw [Finset.univ_nonempty_iff]; exact ⟨⟨0, by omega⟩⟩
  have hneF : (Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2)).Nonempty := by
    refine ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro h; have : (0 : ℕ) = 1 := congrArg Fin.val h; omega
  have hmax_ge : ∀ f : Fin n → ℝ, ∀ i, f i ≤ maxIdx f := by
    intro f i; unfold maxIdx; rw [dif_pos hneU]
    exact Finset.le_sup' f (Finset.mem_univ i)
  have hmax_mem : ∀ f : Fin n → ℝ, ∃ i, maxIdx f = f i := by
    intro f; unfold maxIdx; rw [dif_pos hneU]
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' (s := Finset.univ) (f := f) hneU
    exact ⟨i, hi⟩
  have hmin_mem : ∀ f : Fin n × Fin n → ℝ, ∃ p, p.1 ≠ p.2 ∧ minOffDiag f = f p := by
    intro f; unfold minOffDiag; rw [dif_pos hneF]
    obtain ⟨p, hp, hpeq⟩ := Finset.exists_mem_eq_inf' (s := Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2)) (f := f) hneF
    rw [Finset.mem_filter] at hp
    exact ⟨p, hp.2, hpeq⟩
  have hϕnn : ∀ i j, 0 ≤ ϕ i j := by
    intro i j; by_cases h : i = j
    · subst h; rw [hϕii i]
    · exact (hϕ i j h).1
  have hϕlt : ∀ i j, ϕ i j < Real.pi / 2 := by
    intro i j; by_cases h : i = j
    · subst h; rw [hϕii i]; linarith [Real.pi_pos]
    · exact (hϕ i j h).2
  have hϕle : ∀ i j, ϕ i j ≤ phiMax ϕ := fun i j => le_trans (hmax_ge (ϕ i) j) (hmax_ge (fun i => maxIdx (fun j => ϕ i j)) i)
  have hphiMax_nonneg : 0 ≤ phiMax ϕ := le_trans (hϕnn ⟨0, by omega⟩ ⟨0, by omega⟩) (hϕle _ _)
  have hphiMax_lt : phiMax ϕ < Real.pi / 2 := by
    obtain ⟨a, ha⟩ := hmax_mem (fun i => maxIdx (fun j => ϕ i j))
    obtain ⟨b, hb⟩ := hmax_mem (ϕ a)
    have : phiMax ϕ = ϕ a b := by rw [phiMax, ha, hb]
    rw [this]; exact hϕlt a b
  have hcos_pos : 0 < Real.cos (phiMax ϕ) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hphiMax_lt⟩
  -- GammaMin > 0
  have hGammaMin_pos : 0 < GammaMin D P ϕ := by
    obtain ⟨p, hp, hpeq⟩ := hmin_mem (fun p => P p.1 p.2 / D p.1 * Real.cos (ϕ p.1 p.2))
    have hcos : 0 < Real.cos (ϕ p.1 p.2) :=
      Real.cos_pos_of_mem_Ioo ⟨by
        have := hϕnn p.1 p.2; linarith [Real.pi_pos, this], hϕlt p.1 p.2⟩
    have hterm : 0 < P p.1 p.2 / D p.1 * Real.cos (ϕ p.1 p.2) :=
      mul_pos (div_pos (hP p.1 p.2 hp) (hD p.1)) hcos
    unfold GammaMin
    rw [hpeq]
    exact mul_pos (by exact_mod_cast (show 0 < n by omega)) hterm
  -- GammaCrit ≥ 0
  have hmaxOffDiag_mem : ∀ f : Fin n × Fin n → ℝ, ∃ p, p.1 ≠ p.2 ∧ maxOffDiag f = f p := by
    intro f; unfold maxOffDiag; rw [dif_pos hneF]
    obtain ⟨p, hp, hpeq⟩ := Finset.exists_mem_eq_sup' (s := Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2)) (f := f) hneF
    rw [Finset.mem_filter] at hp
    exact ⟨p, hp.2, hpeq⟩
  have homegaSpread_nonneg : 0 ≤ omegaSpread D ω := by
    obtain ⟨p, -, hpeq⟩ := hmaxOffDiag_mem (fun p => |ω p.1 / D p.1 - ω p.2 / D p.2|)
    rw [omegaSpread, hpeq]; exact abs_nonneg _
  have hlossMax_nonneg : 0 ≤ lossMax D P ϕ := by
    unfold lossMax
    obtain ⟨i0⟩ := hneU
    refine le_trans ?_ (hmax_ge _ i0)
    apply Finset.sum_nonneg
    intro j _
    by_cases h : i0 = j
    · subst h; rw [hPii i0]; simp
    · have hP0 : 0 ≤ P i0 j := (hP i0 j h).le
      have hsin' : 0 ≤ Real.sin (ϕ i0 j) := by
        apply Real.sin_nonneg_of_nonneg_of_le_pi (hϕnn i0 j)
        linarith [hϕlt i0 j, Real.pi_pos]
      exact mul_nonneg (div_nonneg hP0 (hD i0).le) hsin'
  have hGammaCrit_nonneg : 0 ≤ GammaCrit D ω P ϕ := by
    unfold GammaCrit
    exact mul_nonneg (by positivity) (add_nonneg homegaSpread_nonneg (by linarith [hlossMax_nonneg]))
  -- ratio r ∈ [0,1): from h26, cos(phiMax)*GammaCrit < GammaMin * cos(phiMax) ≤ GammaMin
  have hratio_lt : Real.cos (phiMax ϕ) * GammaCrit D ω P ϕ < GammaMin D P ϕ := by
    have h1 : Real.cos (phiMax ϕ) * GammaCrit D ω P ϕ < Real.cos (phiMax ϕ) * GammaMin D P ϕ :=
      mul_lt_mul_of_pos_left h26 hcos_pos
    have h2 : Real.cos (phiMax ϕ) * GammaMin D P ϕ ≤ GammaMin D P ϕ := by
      have hc1 : Real.cos (phiMax ϕ) ≤ 1 := Real.cos_le_one _
      nlinarith [hGammaMin_pos, hc1]
    linarith [h1, h2]
  have hr_nonneg : 0 ≤ Real.cos (phiMax ϕ) * GammaCrit D ω P ϕ / GammaMin D P ϕ :=
    div_nonneg (mul_nonneg hcos_pos.le hGammaCrit_nonneg) hGammaMin_pos.le
  have hr_lt_one : Real.cos (phiMax ϕ) * GammaCrit D ω P ϕ / GammaMin D P ϕ < 1 := by
    rw [div_lt_one hGammaMin_pos]; exact hratio_lt
  have hgammaMin_lt : gammaMin D ω P ϕ < Real.pi / 2 - phiMax ϕ := by
    have hsin_lt : Real.sin (gammaMin D ω P ϕ) < Real.cos (phiMax ϕ) := by
      have hmem : gammaMin D ω P ϕ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
        unfold gammaMin
        exact Real.arcsin_mem_Icc _
      have hsin_eq : Real.sin (gammaMin D ω P ϕ) = Real.cos (phiMax ϕ) * GammaCrit D ω P ϕ / GammaMin D P ϕ := by
        unfold gammaMin
        exact Real.sin_arcsin (by linarith [hr_nonneg]) (le_of_lt hr_lt_one)
      rw [hsin_eq]
      rw [div_lt_iff₀ hGammaMin_pos]
      have := hratio_lt
      nlinarith [this, hGammaMin_pos]
    -- sin(gammaMin) < cos(phiMax) = sin(pi/2 - phiMax), both in [-(π/2), π/2]
    have htarget_eq : Real.sin (Real.pi / 2 - phiMax ϕ) = Real.cos (phiMax ϕ) := Real.sin_pi_div_two_sub _
    have hgammaMin_mem : gammaMin D ω P ϕ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
      unfold gammaMin; exact Real.arcsin_mem_Icc _
    have htarget_mem : (Real.pi / 2 - phiMax ϕ) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
      constructor <;> linarith [hphiMax_nonneg, hphiMax_lt, Real.pi_pos]
    have hmono : Real.sin (gammaMin D ω P ϕ) < Real.sin (Real.pi / 2 - phiMax ϕ) := by
      rw [htarget_eq]; exact hsin_lt
    -- strictMonoOn sin on Icc (-(π/2)) (π/2)
    have hstrict : StrictMonoOn Real.sin (Set.Icc (-(Real.pi / 2)) (Real.pi / 2)) :=
      Real.strictMonoOn_sin
    exact (hstrict.lt_iff_lt hgammaMin_mem htarget_mem).mp hmono
  have hgammaMax_ge : (Real.pi / 2 - phiMax ϕ) ≤ gammaMax D ω P ϕ := by
    have h1 : gammaMin D ω P ϕ ≤ Real.pi / 2 - phiMax ϕ := le_of_lt hgammaMin_lt
    unfold gammaMax
    have h2 : Real.arcsin (Real.cos (phiMax ϕ) * GammaCrit D ω P ϕ / GammaMin D P ϕ) ≤ Real.pi / 2 - phiMax ϕ := h1
    linarith [h2, Real.pi_pos]
  -- apply theorem_V_3 clause 2 at γ = π/2 - phiMax
  have hV3 := (theorem_V_3 hn D ω P ϕ hD hPsymm hP hPii hϕii hϕ h26).2 θ hθ h0
  have hmem : (Real.pi / 2 - phiMax ϕ) ∈ Set.Ioc (gammaMin D ω P ϕ) (gammaMax D ω P ϕ) :=
    ⟨hgammaMin_lt, hgammaMax_ge⟩
  exact hV3.1 _ hmem
end NonuniformKuramoto.CondI
theorem solution {n : ℕ} (hn : 2 ≤ n) (D ω : Fin n → ℝ) (P ϕ : Fin n → Fin n → ℝ)
    (hD : ∀ i, 0 < D i) (hPsymm : ∀ i j, P i j = P j i)
    (hP : ∀ i j, i ≠ j → 0 < P i j) (hPii : ∀ i, P i i = 0) (hϕii : ∀ i, ϕ i i = 0)
    (hϕ : ∀ i j, i ≠ j → 0 ≤ ϕ i j ∧ ϕ i j < Real.pi / 2)
    (h26 : NonuniformKuramoto.CondI.GammaCrit D ω P ϕ < NonuniformKuramoto.CondI.GammaMin D P ϕ)
    (θ : ℝ → Fin n → ℝ) (hθ : NonuniformKuramoto.CondI.IsSolution D ω P ϕ θ) (h0 : NonuniformKuramoto.CondI.ArcOpen (NonuniformKuramoto.CondI.gammaMax D ω P ϕ) (θ 0)) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ t : ℝ, T ≤ t → NonuniformKuramoto.CondI.ArcClosed (Real.pi / 2 - NonuniformKuramoto.CondI.phiMax ϕ) (θ t) :=
  NonuniformKuramoto.CondI.enters_cohesive_arc hn D ω P ϕ hD hPsymm hP hPii hϕii hϕ h26 θ hθ h0
