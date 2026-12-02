-- Prove2me | solution 1 for UnitaryProducts.PaperProof.centered_evolution_pair
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:15:26.890173+00:00
-- url     : https://prove2.me/submissions/f94219c6-c8bb-41fa-b9dc-ab77da51664a

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_89.hex_0e.Def_UnitaryProducts_PaperProof_UniformTruncation
public import Definitions.hex_b7.hex_ff.Def_UnitaryProducts_PaperProof_ThmUnitStepsMax
public import Definitions.hex_0d.hex_82.Def_UnitaryProducts_PaperProof_WalkCutFormula
public import Definitions.hex_a6.hex_09.Def_UnitaryProducts_PaperProof_RotatingFrame
public import Definitions.hex_77.hex_5e.Def_UnitaryProducts_Prose_FineSteps
public import Definitions.hex_69.hex_b7.Def_UnitaryProducts_PaperProof_CenteredUnitSteps
public import Theorems.hex_2d.hex_f3.Thm_UnitaryProducts_PaperProof_integral_rounded_clock
public import Theorems.hex_90.hex_01.Thm_UnitaryProducts_PaperProof_rounded_clock_primitive_regular
public import Theorems.hex_f8.hex_c0.Thm_UnitaryProducts_PaperProof_phase_distance
public import Theorems.hex_80.hex_cb.Thm_UnitaryProducts_PaperProof_scalar_phase_evolution
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper
open UnitaryProducts.Paper.UnitStepsProse
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution {H U V : ℝ → 𝕄} {T : ℕ} (hT : 0 < T)
    (hU : IsEvolution (fun t ↦ H (t / T)) U 0 T)
    (hV : IsEvolution (fun t ↦ H (sample T (t / T))) V 0 T) (b : ℝ) :
    ∃ Ub Vb : ℝ → 𝕄,
      IsEvolution (fun t ↦ H (t / T) - (b * (t / T)) • (1 : 𝕄)) Ub 0 T ∧
      IsEvolution (fun t ↦ H (sample T (t / T)) -
        (b * sample T (t / T)) • (1 : 𝕄)) Vb 0 T ∧
      ‖Vb T - Ub T‖ = ‖V T - U T‖ ∧
      ∀ t, Vb t = Complex.exp (((b / T *
        ∫ u in (0 : ℝ)..t, (UnitStepsProse.clock u : ℝ) : ℝ) : ℂ) * I) • V t := by
  have ht : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  let φ : ℝ → ℝ := fun t ↦ (b / T) * (t ^ 2 / 2)
  let ψ : ℝ → ℝ := fun t ↦ (b / T) * ∫ u in (0 : ℝ)..t, (UnitStepsProse.clock u : ℝ)
  let Ub := fun t ↦ Complex.exp ((φ t : ℂ) * I) • U t
  let Vb := fun t ↦ Complex.exp ((ψ t : ℂ) * I) • V t
  have hφd (t : ℝ) : HasDerivAt φ (b * (t / T)) t := by
    refine (((((hasDerivAt_id t).pow 2).div_const 2).const_mul (b / T)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by dsimp only [id_eq]; ring)
  have hφc : ContinuousOn φ (Icc (0 : ℝ) T) := by dsimp [φ]; fun_prop
  have hUb := scalar_phase_evolution hU hφc (by simp [φ]) ∅ countable_empty
    (fun t _ _ ↦ hφd t)
  obtain ⟨hqc, E, hE, hqd⟩ := rounded_clock_primitive_regular T
  have hψc : ContinuousOn ψ (Icc (0 : ℝ) T) := continuousOn_const.mul hqc
  have hs (t : ℝ) : sample T (t / T) = (UnitStepsProse.clock t : ℝ) / T := by
    simp only [sample, show (T : ℝ) * (t / T) = t by field_simp]
  have hψd (t : ℝ) (htm : t ∈ Ioo (0 : ℝ) T) (hn : t ∉ E) :
      HasDerivAt ψ (b * sample T (t / T)) t := by
    refine (((hqd t htm hn).const_mul (b / T)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    rw [hs]
    ring
  have hVb := scalar_phase_evolution hV hψc (by simp [ψ]) E hE hψd
  refine ⟨Ub, Vb, ?_, ?_, ?_, fun _ ↦ rfl⟩
  · simpa only [Complex.coe_smul] using hUb
  · simpa only [Complex.coe_smul] using hVb
  · have he : ψ T = φ T := by dsimp [ψ, φ]; rw [integral_rounded_clock]
    dsimp [Ub, Vb]
    rw [he]
    exact phase_distance (φ T) (V T) (U T)
end UnitaryProducts.PaperProof
