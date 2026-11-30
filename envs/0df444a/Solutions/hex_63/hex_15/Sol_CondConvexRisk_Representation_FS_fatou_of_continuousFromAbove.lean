-- Prove2me | solution 1 for CondConvexRisk.Representation.FS.fatou_of_continuousFromAbove
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:39:58.80371+00:00
-- url     : https://prove2.me/submissions/222f2802-87df-429f-88d1-1df70938aa6b

import Mathlib
import Definitions.hex_cb.hex_8d.Def_CondConvexRisk_Representation_UncondConvexRisk

open MeasureTheory Filter Topology

open CondConvexRisk.Representation

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ρ₀ : (Ω → ℝ) → ℝ) (hρ₀ : IsConvexRiskMeasure P ρ₀)
    (hcont : IsContinuousFromAbove₀ P ρ₀) (Y : ℕ → Ω → ℝ) (Y' : Ω → ℝ) (R c : ℝ)
    (hY : ∀ n, MemLp (Y n) ⊤ P) (hbd : ∀ n, ∀ᵐ ω ∂P, |Y n ω| ≤ R)
    (hY' : AEStronglyMeasurable Y' P)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n => Y n ω) atTop (𝓝 (Y' ω)))
    (hc : ∀ n, ρ₀ (Y n) ≤ c) :
    MemLp Y' ⊤ P ∧ ρ₀ Y' ≤ c := by
  -- clipped sequence
  set W : ℕ → Ω → ℝ := fun j ω => max (min (Y j ω) R) (-R) with hWdef
  have hWle : ∀ j ω, W j ω ≤ max R (-R) := fun j ω =>
    max_le_max (min_le_right _ _) le_rfl
  have hWge : ∀ j ω, -R ≤ W j ω := fun j ω => le_max_right _ _
  have hWeq : ∀ j, W j =ᵐ[P] Y j := by
    intro j
    filter_upwards [hbd j] with ω hω
    have h1 := (abs_le.mp hω)
    simp only [hWdef]
    rw [min_eq_left h1.2, max_eq_left h1.1]
  have hWmem : ∀ j, MemLp (W j) ⊤ P := fun j => (hY j).ae_eq (hWeq j).symm
  have hρW : ∀ j, ρ₀ (W j) = ρ₀ (Y j) :=
    fun j => hρ₀.ae_congr _ _ (hWmem j) (hY j) (hWeq j)
  -- running suprema
  set M : ℝ := max R (-R) with hM
  have hbddW : ∀ k ω, BddAbove (Set.range fun j => W (k + j) ω) := by
    intro k ω
    exact ⟨M, by rintro _ ⟨j, rfl⟩; exact hWle _ _⟩
  set Z : ℕ → Ω → ℝ := fun k ω => ⨆ j, W (k + j) ω with hZdef
  have hZge : ∀ k ω, W k ω ≤ Z k ω := by
    intro k ω
    have := le_ciSup (hbddW k ω) 0
    simpa using this
  have hZle : ∀ k ω, Z k ω ≤ M := fun k ω => ciSup_le fun j => hWle _ _
  have hZmeas : ∀ k, AEStronglyMeasurable (Z k) P := by
    intro k
    have : ∀ j, AEMeasurable (W (k + j)) P := fun j => (hWmem (k + j)).1.aemeasurable
    exact (AEMeasurable.iSup this).aestronglyMeasurable
  have hZmem : ∀ k, MemLp (Z k) ⊤ P := by
    intro k
    refine memLp_top_of_bound (hZmeas k) M (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · have h1 := hWge k ω
      have h2 := hZge k ω
      have h3 : -M ≤ -R := by simp [hM]
      linarith
    · exact hZle k ω
  have hZanti : ∀ ω, Antitone fun k => Z k ω := by
    intro ω k k' hkk'
    apply ciSup_le
    intro j
    have := le_ciSup (hbddW k ω) (j + (k' - k))
    have e : k + (j + (k' - k)) = k' + j := by omega
    rw [e] at this
    exact this
  -- the limit is bounded
  have hY'bd : ∀ᵐ ω ∂P, |Y' ω| ≤ R := by
    filter_upwards [hlim, ae_all_iff.2 hbd] with ω hω hb
    exact le_of_tendsto' ((continuous_abs.tendsto _).comp hω) (fun n => hb n)
  have hY'mem : MemLp Y' ⊤ P :=
    memLp_top_of_bound hY' R (by filter_upwards [hY'bd] with ω h; simpa using h)
  refine ⟨hY'mem, ?_⟩
  -- Z k → Y' a.e.
  have hZlim : ∀ᵐ ω ∂P, Antitone (fun n => Z n ω) ∧
      Tendsto (fun n => Z n ω) atTop (𝓝 (Y' ω)) := by
    filter_upwards [hlim, ae_all_iff.2 hbd] with ω hω hb
    refine ⟨hZanti ω, ?_⟩
    have hWY : ∀ j, W j ω = Y j ω := by
      intro j
      have h1 := abs_le.mp (hb j)
      simp only [hWdef]
      rw [min_eq_left h1.2, max_eq_left h1.1]
    rw [Metric.tendsto_atTop] at hω ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hω (ε / 2) (by linarith)
    refine ⟨N, fun k hk => ?_⟩
    rw [Real.dist_eq, abs_lt]
    have hup : Z k ω ≤ Y' ω + ε / 2 := by
      apply ciSup_le
      intro j
      rw [hWY]
      have := hN (k + j) (by omega)
      rw [Real.dist_eq, abs_lt] at this
      linarith
    have hlo : Y' ω - ε / 2 < Z k ω := by
      have h1 := hZge k ω
      rw [hWY] at h1
      have := hN k hk
      rw [Real.dist_eq, abs_lt] at this
      linarith
    constructor <;> linarith
  obtain ⟨-, hT⟩ := hcont Z Y' hZmem hY'mem hZlim
  refine le_of_tendsto' hT fun n => ?_
  have h1 : ρ₀ (Z n) ≤ ρ₀ (W n) :=
    hρ₀.monotone _ _ (hWmem n) (hZmem n) (ae_of_all _ fun ω => hZge n ω)
  rw [hρW] at h1
  exact h1.trans (hc n)
