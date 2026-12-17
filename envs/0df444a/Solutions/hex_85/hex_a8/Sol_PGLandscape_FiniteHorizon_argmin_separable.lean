-- Prove2me | solution 1 for PGLandscape.FiniteHorizon.argmin_separable
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-17T18:26:53.550431+00:00
-- url     : https://prove2.me/submissions/d73ff48f-a10d-4fe2-aaa0-736ed8083ade

import Mathlib
import Definitions.hex_91.hex_9b.Def_PGLandscape_Closure_MDP
import Definitions.hex_f8.hex_db.Def_PGLandscape_Closure_Conditions
import Definitions.hex_52.hex_28.Def_PGLandscape_FiniteHorizon_Stages
set_option autoImplicit false
namespace PGLandscape.FiniteHorizon

open MeasureTheory ProbabilityTheory PGLandscape.Closure

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]

theorem G_meas (M : MDP S A) (π : MPolicy S A) (J : S → ℝ) (hJm : Measurable J) :
    Measurable (bellmanPi M π.1 J) := by
  unfold bellmanPi
  have h1 : Measurable (fun s => M.g (s, π.1 s)) :=
    M.g_measurable.comp (measurable_id.prodMk π.2)
  have h2 : Measurable (fun p : S × A => ∫ s', J s' ∂(M.P p)) :=
    (hJm.stronglyMeasurable.integral_kernel (κ := M.P)).measurable
  exact h1.add (measurable_const.mul (h2.comp (measurable_id.prodMk π.2)))

theorem G_bdd (M : MDP S A) (J : S → ℝ) (C : ℝ) (hJ : ∀ s, |J s| ≤ C) :
    ∃ B : ℝ, ∀ (π : S → A) s, |bellmanPi M π J s| ≤ B := by
  obtain ⟨Cg, hg⟩ := M.g_bounded
  refine ⟨Cg + M.γ * C, fun π s => ?_⟩
  unfold bellmanPi
  have hI : |∫ s', J s' ∂(M.P (s, π s))| ≤ C := by
    have := norm_integral_le_of_norm_le_const (μ := M.P (s, π s)) (f := J) (C := C)
      (Filter.Eventually.of_forall (fun x => by simpa using hJ x))
    simpa using this
  have h1 := abs_le.1 (hg (s, π s))
  have h2 := abs_le.1 hI
  have h3 := mul_le_mul_of_nonneg_left h2.2 M.γ_pos.le
  have h4 := mul_le_mul_of_nonneg_left h2.1 M.γ_pos.le
  rw [abs_le]; constructor <;> nlinarith

theorem G_int (M : MDP S A) (π : MPolicy S A) (J : S → ℝ) (hJm : Measurable J)
    (hJb : ∃ C : ℝ, ∀ s, |J s| ≤ C) (η : Measure S) [IsFiniteMeasure η] :
    Integrable (bellmanPi M π.1 J) η := by
  obtain ⟨C, hC⟩ := hJb
  obtain ⟨B, hB⟩ := G_bdd M J C hC
  exact Integrable.of_bound (G_meas M π J hJm).aestronglyMeasurable B
    (ae_of_all _ fun s => by simpa [Real.norm_eq_abs] using hB π.1 s)

theorem tau_eq (M : MDP S A) (H : ℕ) (stage : S → ℕ) (τ : S) (hS : IsStaged M H stage τ)
    (π π' : S → A) (J : S → ℝ) (s : S) (hs : stage s = H + 1) :
    bellmanPi M π J s = bellmanPi M π' J s := by
  have hsτ : s = τ := (hS.2.2.2.1 s).1 hs
  subst hsτ
  have hmeas : MeasurableSet ({s} : Set S) := by
    have : ({s} : Set S) = stage ⁻¹' {H + 1} := by
      ext x; simp only [Set.mem_singleton_iff, Set.mem_preimage]; exact (hS.2.2.2.1 x).symm
    rw [this]; exact hS.1 (measurableSet_singleton _)
  have key : ∀ a, ∫ s', J s' ∂(M.P (s, a)) = J s := by
    intro a
    have hae : ∀ᵐ s' ∂(M.P (s, a)), s' = s := by
      rw [ae_iff]
      have h0 : M.P (s, a) ({s} : Set S)ᶜ = 0 :=
        (prob_compl_eq_zero_iff hmeas).2 (hS.2.2.2.2 a).1
      exact h0
    calc ∫ s', J s' ∂(M.P (s, a)) = ∫ _s', J s ∂(M.P (s, a)) :=
          integral_congr_ae (hae.mono fun x hx => by rw [hx])
      _ = J s := by simp
  simp only [bellmanPi, key, (hS.2.2.2.2 _).2]

theorem sum_decomp (H : ℕ) (stage : S → ℕ) (hst : Measurable stage)
    (hb : ∀ s, 1 ≤ stage s ∧ stage s ≤ H + 1) (η : Measure S) (G : S → ℝ)
    (hG : Integrable G η) :
    ∫ s, G s ∂η = ∑ h ∈ Finset.Icc 1 (H + 1), ∫ s in {s | stage s = h}, G s ∂η := by
  have hU : (⋃ h ∈ Finset.Icc 1 (H + 1), {s | stage s = h}) = Set.univ := by
    ext s
    simp only [Set.mem_iUnion, Set.mem_setOf_eq, Finset.mem_Icc, Set.mem_univ, iff_true]
    exact ⟨stage s, ⟨(hb s).1, (hb s).2⟩, rfl⟩
  have := integral_biUnion_finset (μ := η) (f := G) (Finset.Icc 1 (H + 1))
    (s := fun h => {s | stage s = h})
    (fun h _ => hst (measurableSet_singleton h))
    (by
      intro i _ j _ hij
      simp only [Function.onFun]
      exact Set.disjoint_left.2 fun x hx hx' => hij (by
        have a : stage x = i := hx
        have b : stage x = j := hx'
        omega))
    (fun h _ => hG.integrableOn)
  rw [hU, Measure.restrict_univ] at this
  exact this

theorem K_diff (M : MDP S A) (stage : S → ℕ) (hst : Measurable stage) (h : ℕ)
    (π1 π2 : MPolicy S A) (J : S → ℝ) (hJm : Measurable J)
    (hJb : ∃ C : ℝ, ∀ s, |J s| ≤ C) (η : Measure S) [IsFiniteMeasure η]
    (hagree : ∀ s, stage s ≠ h → bellmanPi M π1.1 J s = bellmanPi M π2.1 J s) :
    bellmanObj M π1.1 η J - bellmanObj M π2.1 η J =
      stageObj M stage h π1.1 η J - stageObj M stage h π2.1 η J := by
  have hSet : MeasurableSet {s | stage s = h} := hst (measurableSet_singleton h)
  unfold bellmanObj stageObj
  rw [← integral_add_compl hSet (G_int M π1 J hJm hJb η),
    ← integral_add_compl hSet (G_int M π2 J hJm hJb η)]
  have : ∫ s in {s | stage s = h}ᶜ, bellmanPi M π1.1 J s ∂η =
      ∫ s in {s | stage s = h}ᶜ, bellmanPi M π2.1 J s ∂η :=
    setIntegral_congr_fun hSet.compl (fun s hs => hagree s hs)
  rw [this]; ring

theorem main {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : PGLandscape.Closure.MDP S A) {d : ℕ} (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (πθ : EuclideanSpace ℝ (Fin d) → PGLandscape.Closure.MPolicy S A) (H : ℕ) (stage : S → ℕ) (τ : S)
    (blk : Fin d → ℕ) (hC3 : Condition3 M H stage τ blk Θ πθ)
    (η : Measure S) [IsFiniteMeasure η] (J : S → ℝ) (hJm : Measurable J)
    (hJb : ∃ C : ℝ, ∀ s, |J s| ≤ C) (θ : EuclideanSpace ℝ (Fin d)) (hθ : θ ∈ Θ) :
    (∀ θ' ∈ Θ, PGLandscape.Closure.bellmanObj M (πθ θ).1 η J ≤ PGLandscape.Closure.bellmanObj M (πθ θ').1 η J) ↔
      ∀ h : ℕ, 1 ≤ h → h ≤ H → ∀ x ∈ blockSection blk h Θ θ,
        stageObj M stage h (πθ θ).1 η J ≤ stageObj M stage h (πθ x).1 η J := by
  obtain ⟨hS, hblk, hclos, hdep⟩ := hC3
  have hst : Measurable stage := hS.1
  have hb : ∀ s, 1 ≤ stage s ∧ stage s ≤ H + 1 := hS.2.1
  constructor
  · intro hmin h h1 hH x hx
    obtain ⟨θ', hθ', rfl⟩ := hx
    have hxΘ := hclos θ hθ θ' hθ' h
    have hle := hmin _ hxΘ
    have hk := K_diff M stage hst h (πθ (blockSwap blk h θ' θ)) (πθ θ) J hJm hJb η (by
      intro s hs
      by_cases hsH : stage s ≤ H
      · have : (πθ (blockSwap blk h θ' θ)).1 s = (πθ θ).1 s := by
          refine hdep _ _ s hsH (fun i hi => ?_)
          have : blk i ≠ h := by rw [hi]; exact hs
          simp [blockSwap, this]
        simp only [bellmanPi, this]
      · exact tau_eq M H stage τ hS _ _ J s (by have := (hb s).2; omega))
    linarith
  · intro hall θ' hθ'
    unfold bellmanObj
    rw [sum_decomp H stage hst hb η _ (G_int M (πθ θ) J hJm hJb η),
      sum_decomp H stage hst hb η _ (G_int M (πθ θ') J hJm hJb η)]
    refine Finset.sum_le_sum (fun h hh => ?_)
    rw [Finset.mem_Icc] at hh
    by_cases hH : h ≤ H
    · have hmem : blockSwap blk h θ' θ ∈ blockSection blk h Θ θ := ⟨θ', hθ', rfl⟩
      have h1 := hall h hh.1 hH _ hmem
      have h2 : stageObj M stage h (πθ (blockSwap blk h θ' θ)).1 η J =
          stageObj M stage h (πθ θ').1 η J := by
        unfold stageObj
        refine setIntegral_congr_fun (hst (measurableSet_singleton h)) (fun s hs => ?_)
        have hs' : stage s = h := hs
        have : (πθ (blockSwap blk h θ' θ)).1 s = (πθ θ').1 s := by
          refine hdep _ _ s (by omega) (fun i hi => ?_)
          have : blk i = h := hi.trans hs'
          simp [blockSwap, this]
        simp only [bellmanPi, this]
      rw [h2] at h1
      exact h1
    · have hh' : h = H + 1 := by omega
      refine le_of_eq (setIntegral_congr_fun (hst (measurableSet_singleton h)) (fun s hs => ?_))
      exact tau_eq M H stage τ hS _ _ J s (by have : stage s = h := hs; omega)

end PGLandscape.FiniteHorizon

theorem solution {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : PGLandscape.Closure.MDP S A) {d : ℕ} (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (πθ : EuclideanSpace ℝ (Fin d) → PGLandscape.Closure.MPolicy S A) (H : ℕ) (stage : S → ℕ) (τ : S)
    (blk : Fin d → ℕ) (hC3 : PGLandscape.FiniteHorizon.Condition3 M H stage τ blk Θ πθ)
    (η : MeasureTheory.Measure S) [MeasureTheory.IsFiniteMeasure η] (J : S → ℝ) (hJm : Measurable J)
    (hJb : ∃ C : ℝ, ∀ s, |J s| ≤ C) (θ : EuclideanSpace ℝ (Fin d)) (hθ : θ ∈ Θ) :
    (∀ θ' ∈ Θ, PGLandscape.Closure.bellmanObj M (πθ θ).1 η J ≤ PGLandscape.Closure.bellmanObj M (πθ θ').1 η J) ↔
      ∀ h : ℕ, 1 ≤ h → h ≤ H → ∀ x ∈ PGLandscape.FiniteHorizon.blockSection blk h Θ θ,
        PGLandscape.FiniteHorizon.stageObj M stage h (πθ θ).1 η J ≤ PGLandscape.FiniteHorizon.stageObj M stage h (πθ x).1 η J :=
  PGLandscape.FiniteHorizon.main M Θ πθ H stage τ blk hC3 η J hJm hJb θ hθ
