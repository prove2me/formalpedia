-- Prove2me | solution 1 for MFIrrev.Equilibrium.vStop_free_boundary
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T18:03:30.412526+00:00
-- url     : https://prove2.me/submissions/eee0b85e-7a8c-4be3-9a55-362fb2d66659
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_45.hex_f7.Thm_MFIrrev_Equilibrium_vStop_concave
import Theorems.hex_5a.hex_31.Thm_MFIrrev_Equilibrium_vStop_continuation_ode
import Theorems.hex_c0.hex_ef.Thm_MFIrrev_Equilibrium_vStop_C1
import Theorems.hex_ed.hex_21.Thm_MFIrrev_Equilibrium_vStop_antitone
import Theorems.hex_a1.hex_d7.Thm_MFIrrev_Equilibrium_vStop_le_kappa

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace MFIrrevFB
open MFIrrev.Equilibrium

lemma gen_sum (m : Params) (j : Fin 2) : ∃ o : Fin 2, ∀ w : Fin 2 → ℝ,
    ∑ k, genMat m j k * w k = -(m.p j) * w j + m.p j * w o := by
  fin_cases j
  · exact ⟨1, fun w => by simp [genMat, Fin.sum_univ_two]⟩
  · exact ⟨0, fun w => by simp [genMat, Fin.sum_univ_two]; ring⟩

/-- a function that is constant on an open set has vanishing first and second derivatives there -/
lemma deriv_const_near {f : ℝ → ℝ} {c y : ℝ} {U : Set ℝ} (hU : IsOpen U) (hy : y ∈ U)
    (hf : ∀ z ∈ U, f z = c) : deriv f y = 0 ∧ deriv (deriv f) y = 0 := by
  have h1 : ∀ z ∈ U, deriv f z = 0 := by
    intro z hz
    have : f =ᶠ[𝓝 z] fun _ => c := by
      filter_upwards [hU.mem_nhds hz] with u hu using hf u hu
    rw [this.deriv_eq]; simp
  refine ⟨h1 y hy, ?_⟩
  have : deriv f =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
    filter_upwards [hU.mem_nhds hy] with u hu using h1 u hu
  rw [this.deriv_eq]; simp

/-- the analytic core: concavity, `C¹`, the ODE in the continuation region and flatness in the
stopping region give the obstacle inequality and the local bound on the second derivative -/
theorem fb_analytic (m : Params) (hσ : ∀ j, 0 < m.σ j) (hp : ∀ j, 0 < m.p j ∧ m.p j < 1)
    (hc : 0 < m.c) (Q : Fin 2 → ℝ)
    (w : ℝ → Fin 2 → ℝ) (a : Fin 2 → ℝ) (ha : ∀ j, 0 ≤ a j)
    (hC1 : ∀ j, ContDiffOn ℝ 1 (fun y => w y j) (Ioi 0))
    (hC2 : ∀ j, ContDiffOn ℝ 2 (fun y => w y j) (Ioi (a j)))
    (hode : ∀ j, ∀ y : ℝ, a j < y →
      genLbar m w y j - (m.ρ + m.δ) * w y j + eta m Q j - 2 * m.c * y = 0)
    (hconc : ∀ j, ConcaveOn ℝ (Ici 0) (fun y => w y j))
    (hanti : ∀ j, AntitoneOn (fun y => w y j) (Ioi 0))
    (hflat : ∀ j, ∀ y : ℝ, 0 < y → y ≤ a j → w y j = m.κ) :
    (∀ j, ∀ K : Set ℝ, IsCompact K → K ⊆ Ioi 0 → ∃ C : ℝ, ∀ y ∈ K, y ≠ a j →
        |deriv (deriv fun z => w z j) y| ≤ C) ∧
    (∀ j, ∀ y : ℝ, 0 < y → y < a j →
        genLbar m w y j - (m.ρ + m.δ) * w y j + eta m Q j - 2 * m.c * y ≥ 0) := by
  -- the coefficient function obtained from the ODE: `σ²/2 · y² · w'' = Kf`
  have hD : ∀ j, ContinuousOn (deriv fun z => w z j) (Ioi 0) := fun j =>
    (hC1 j).continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl
  have hW : ∀ j, ContinuousOn (fun z => w z j) (Ioi 0) := fun j => (hC1 j).continuousOn
  have hode' : ∀ j, ∀ o : Fin 2, (∀ u : Fin 2 → ℝ,
      ∑ k, genMat m j k * u k = -(m.p j) * u j + m.p j * u o) → ∀ y : ℝ, a j < y →
      m.σ j ^ 2 / 2 * y ^ 2 * deriv (deriv fun z => w z j) y =
        (m.δ - m.σ j ^ 2) * y * deriv (fun z => w z j) y + (m.p j + (m.ρ + m.δ)) * w y j
          - m.p j * w y o - eta m Q j + 2 * m.c * y := by
    intro j o ho y hy
    have h := hode j y hy
    unfold genLbar at h
    rw [ho (fun k => w y k)] at h
    linarith
  constructor
  · intro j K hK hK0
    obtain ⟨o, ho⟩ := gen_sum m j
    set F : ℝ → ℝ := fun z => 2 / (m.σ j ^ 2 * z ^ 2) *
      ((m.δ - m.σ j ^ 2) * z * deriv (fun z => w z j) z + (m.p j + (m.ρ + m.δ)) * w z j
          - m.p j * w z o - eta m Q j + 2 * m.c * z) with hF
    have hFc : ContinuousOn F (Ioi 0) := by
      apply ContinuousOn.mul
      · apply ContinuousOn.div continuousOn_const (by fun_prop)
        intro z hz
        have : 0 < z := hz
        have := hσ j
        positivity
      · refine ContinuousOn.add (ContinuousOn.sub (ContinuousOn.sub (ContinuousOn.add ?_ ?_) ?_)
          continuousOn_const) (continuousOn_const.mul continuousOn_id)
        · exact ((continuousOn_const.mul continuousOn_id).mul (hD j))
        · exact continuousOn_const.mul (hW j)
        · exact continuousOn_const.mul (hW o)
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hFc.mono hK0)
    refine ⟨C, fun y hy hne => ?_⟩
    have hy0 : 0 < y := hK0 hy
    have hCy : ‖F y‖ ≤ C := hC y hy
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := (deriv_const_near (f := fun z => w z j) (c := m.κ) isOpen_Ioo
        (show y ∈ Ioo 0 (a j) from ⟨hy0, hlt⟩) fun z hz => hflat j z hz.1 hz.2.le).2
      rw [this, abs_zero]
      exact (norm_nonneg _).trans hCy
    · have h := hode' j o ho y hgt
      have hs : 0 < m.σ j ^ 2 * y ^ 2 := by have := hσ j; positivity
      have : deriv (deriv fun z => w z j) y = F y := by
        rw [hF]
        simp only
        rw [← h]
        have hs' : m.σ j ≠ 0 := (hσ j).ne'
        have hy' : y ≠ 0 := hy0.ne'
        field_simp
      rw [this]
      simpa [Real.norm_eq_abs] using hCy
  · intro j y hy hya
    obtain ⟨o, ho⟩ := gen_sum m j
    have haj : 0 < a j := hy.trans hya
    have hd := deriv_const_near (f := fun z => w z j) (c := m.κ) isOpen_Ioo
      (show y ∈ Ioo 0 (a j) from ⟨hy, hya⟩) fun z hz => hflat j z hz.1 hz.2.le
    -- the derivative vanishes at the free boundary
    have hDa : deriv (fun z => w z j) (a j) = 0 := by
      have hc1 : ContinuousWithinAt (deriv fun z => w z j) (Iio (a j)) (a j) :=
        ((hD j).continuousAt (Ioi_mem_nhds haj)).continuousWithinAt
      have hev : (deriv fun z => w z j) =ᶠ[𝓝[<] (a j)] fun _ => 0 := by
        filter_upwards [Ioo_mem_nhdsLT haj] with z hz
        exact (deriv_const_near (f := fun z => w z j) (c := m.κ) isOpen_Ioo hz
          fun u hu => hflat j u hu.1 hu.2.le).1
      have ht := hc1.tendsto
      have ht2 : Tendsto (deriv fun z => w z j) (𝓝[<] (a j)) (𝓝 0) :=
        (tendsto_const_nhds (x := (0 : ℝ))).congr' hev.symm
      exact tendsto_nhds_unique ht ht2
    -- the right-hand side of the ODE is nonpositive in the continuation region (concavity)
    set Kf : ℝ → ℝ := fun z =>
      (m.δ - m.σ j ^ 2) * z * deriv (fun z => w z j) z + (m.p j + (m.ρ + m.δ)) * w z j
        - m.p j * w z o - eta m Q j + 2 * m.c * z with hKf
    have hKneg : ∀ z, a j < z → Kf z ≤ 0 := by
      intro z hz
      have hz0 : 0 < z := haj.trans hz
      have hanti' : AntitoneOn (deriv fun z => w z j) (Ioi (a j)) := by
        apply ConcaveOn.antitoneOn_deriv ((hconc j).subset (fun u hu => le_of_lt (haj.trans hu))
          (convex_Ioi _))
        intro u hu
        exact ((hC1 j).differentiableOn one_ne_zero u (haj.trans hu)).differentiableAt
          (Ioi_mem_nhds (haj.trans hu))
      have hdd : deriv (deriv fun z => w z j) z ≤ 0 := by
        rw [← derivWithin_of_isOpen isOpen_Ioi hz]
        exact hanti'.derivWithin_nonpos
      have h := hode' j o ho z hz
      have : 0 ≤ m.σ j ^ 2 / 2 * z ^ 2 := by positivity
      have := mul_nonpos_of_nonneg_of_nonpos this hdd
      rw [hKf]; simp only; linarith
    have hKc : ContinuousWithinAt Kf (Ioi (a j)) (a j) := by
      have hca : ∀ f : ℝ → ℝ, ContinuousOn f (Ioi 0) → ContinuousWithinAt f (Ioi (a j)) (a j) :=
        fun f hf => (hf.continuousAt (Ioi_mem_nhds haj)).continuousWithinAt
      rw [hKf]
      apply ContinuousWithinAt.add _ (continuousWithinAt_const.mul continuousWithinAt_id)
      apply ContinuousWithinAt.sub _ continuousWithinAt_const
      apply ContinuousWithinAt.sub
      apply ContinuousWithinAt.add
      · exact (continuousWithinAt_const.mul continuousWithinAt_id).mul (hca _ (hD j))
      · exact continuousWithinAt_const.mul (hca _ (hW j))
      · exact continuousWithinAt_const.mul (hca _ (hW o))
    have hKa : Kf (a j) ≤ 0 := by
      apply le_of_tendsto hKc.tendsto
      filter_upwards [self_mem_nhdsWithin] with z hz using hKneg z hz
    have hwa : w (a j) j = m.κ := hflat j (a j) haj le_rfl
    have hgo : w (a j) o ≤ w y o := hanti o hy haj hya.le
    have hp0 := (hp j).1
    -- assemble at `y`
    unfold genLbar
    rw [ho (fun k => w y k), hd.1, hd.2, hflat j y hy hya.le]
    rw [hKf] at hKa
    simp only [hDa, hwa, mul_zero] at hKa
    have : m.p j * w (a j) o ≤ m.p j * w y o := mul_le_mul_of_nonneg_left hgo hp0.le
    nlinarith [hc]

end MFIrrevFB

open MFIrrev.Equilibrium in
theorem solution (m : Params) (hδ : 0 < m.δ) (hσ : ∀ j, 0 < m.σ j)
    (hp : ∀ j, 0 < m.p j ∧ m.p j < 1)
    (hρ : 0 < m.ρ) (hc : 0 < m.c) (hκ : 0 < m.κ) (hφ : ∀ j, 0 < m.φ j) (hζ : ∀ j, 0 < m.ζ j)
    (hα0 : 0 < m.α) (hα1 : m.α < 1) (hφρδ : ∀ j, m.ρ + m.δ < m.φ j)
    (hA21 : 2 * max (m.σ 0 ^ 2) (m.σ 1 ^ 2) < m.ρ)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (S : Setting Ω) (hS : IsSetting m P S)
    (Q : Fin 2 → ℝ) (hQ : ∀ j, 0 < Q j)
    (a : Fin 2 → ℝ) (ha : ∀ j, 0 ≤ a j)
    (hreg : ∀ j, ∀ y : ℝ, 0 < y → (vStop m P S Q y j < m.κ ↔ a j < y)) :
      (∀ j, ContDiffOn ℝ 2 (fun y => vStop m P S Q y j) (Ioi (a j))) ∧
      (∀ j, ∀ K : Set ℝ, IsCompact K → K ⊆ Ioi 0 → ∃ C : ℝ, ∀ y ∈ K, y ≠ a j →
        |deriv (deriv fun z => vStop m P S Q z j) y| ≤ C) ∧
      (∀ j, ∀ y : ℝ, 0 < y → y < a j →
        genLbar m (fun z k => vStop m P S Q z k) y j - (m.ρ + m.δ) * vStop m P S Q y j
          + eta m Q j - 2 * m.c * y ≥ 0) ∧
      (∀ j, ∀ y : ℝ, a j < y →
        genLbar m (fun z k => vStop m P S Q z k) y j - (m.ρ + m.δ) * vStop m P S Q y j
          + eta m Q j - 2 * m.c * y = 0) := by
  obtain ⟨hC2, hode⟩ := vStop_continuation_ode m hδ hσ hp hρ hc hκ hφ hζ hα0 hα1 hφρδ hA21
    P S hS Q hQ a ha hreg
  have hC1 := vStop_C1 m hδ hσ hp hρ hc hκ hφ hζ hα0 hα1 hφρδ hA21 P S hS Q hQ
  have hconc := vStop_concave m hδ hσ hp hρ hc hκ hφ hζ hα0 hα1 hφρδ hA21 P S hS Q hQ
  have hanti := vStop_antitone m hδ hσ hp hρ hc hκ hφ hζ hα0 hα1 hφρδ hA21 P S hS Q hQ
  have hle := vStop_le_kappa m hδ hσ hp hρ hc hκ hφ hζ hα0 hα1 hφρδ hA21 P S hS Q hQ
  have hflat : ∀ j, ∀ y : ℝ, 0 < y → y ≤ a j → vStop m P S Q y j = m.κ := by
    intro j y hy hya
    have h1 : ¬ vStop m P S Q y j < m.κ := fun h => absurd ((hreg j y hy).1 h) (not_lt.2 hya)
    exact le_antisymm (hle j y hy) (not_lt.1 h1)
  obtain ⟨h2, h3⟩ := MFIrrevFB.fb_analytic m hσ hp hc Q (fun z k => vStop m P S Q z k) a ha
    hC1 hC2 hode hconc hanti hflat
  exact ⟨hC2, h2, h3, hode⟩
