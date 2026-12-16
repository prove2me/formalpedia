-- Prove2me | solution 1 for GlobalTheory.T.eq_one_of_forall_circle_char_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T13:24:58.891877+00:00
-- url     : https://prove2.me/submissions/84258f94-fd21-4b42-b9ff-33a5636779bf

import Mathlib
import Definitions.hex_ff.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexCharEqOneOfForallCircleChar
import Mathlib
import Definitions.hex_1e.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormPeriodSq
import Definitions.hex_08.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_Hilbert90IntegralIdelesOfMovedPrimes
import Definitions.hex_25.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicUnitaryCharacterTrivialAtNonsplitPlace
import Definitions.hex_94.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardLatticeDoubleCosetClassesStabilisers
import Definitions.hex_27.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPrimeIffNonSplitPlaceIdempotent
import Definitions.hex_a9.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteAdelicPointUnitaryGroupGramOne
import Definitions.hex_8f.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepLatticeStabilizerVacuumEqDetCharSmul
import Definitions.hex_bd.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaCosetIndicatorReadingSphericalOffModulus
import Definitions.hex_2a.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexCharEqOneOfForallCircleCharStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem _root_.solution : ∀ {G : Type} [Group G] (ν : G →* ℂˣ) (x : G), (∀ μ : G →* Circle, (∀ g, ν g = 1 → μ g = 1) → μ x = 1) → ν x = 1 := by
  intro G _ ν x h
  have hne : ∀ g, (ν g : ℂ) ≠ 0 := fun g => (ν g).ne_zero
  have hnp : ∀ g, 0 < ‖(ν g : ℂ)‖ := fun g => norm_pos_iff.2 (hne g)
  let μ1 : G →* Circle :=
    { toFun := fun g => ⟨(ν g : ℂ) / (‖(ν g : ℂ)‖ : ℂ), by
        rw [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk, mem_sphere_zero_iff_norm]
        rw [norm_div, Complex.norm_real, norm_norm, div_self (hnp g).ne']⟩
      map_one' := by apply Subtype.ext; simp
      map_mul' := by
        intro a b; apply Subtype.ext
        change (ν (a * b) : ℂ) / (‖(ν (a * b) : ℂ)‖ : ℂ) = (ν a : ℂ) / (‖(ν a : ℂ)‖ : ℂ) * ((ν b : ℂ) / (‖(ν b : ℂ)‖ : ℂ))
        rw [map_mul, Units.val_mul, norm_mul, Complex.ofReal_mul]
        field_simp }
  have h1 := h μ1 (fun g hg => by apply Subtype.ext; change (ν g : ℂ) / (‖(ν g : ℂ)‖ : ℂ) = 1; simp [hg])
  have e1 : (ν x : ℂ) = (‖(ν x : ℂ)‖ : ℂ) := by
    have := congrArg (fun z : Circle => (z : ℂ)) h1
    simp only [μ1, MonoidHom.coe_mk, OneHom.coe_mk] at this
    change (ν x : ℂ) / (‖(ν x : ℂ)‖ : ℂ) = 1 at this
    have hn : ((‖(ν x : ℂ)‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (hnp x).ne'
    field_simp at this; exact this
  let μ2 : ℝ → G →* Circle := fun t =>
    { toFun := fun g => Circle.exp (t * Real.log ‖(ν g : ℂ)‖)
      map_one' := by simp
      map_mul' := by
        intro a b
        rw [ν.map_mul, Units.val_mul, norm_mul, Real.log_mul (hnp a).ne' (hnp b).ne', mul_add, Circle.exp_add] }
  have hlog : Real.log ‖(ν x : ℂ)‖ = 0 := by
    by_contra hl
    have h2 := h (μ2 (Real.pi / Real.log ‖(ν x : ℂ)‖)) (fun g hg => by simp [μ2, hg])
    simp only [μ2, MonoidHom.coe_mk, OneHom.coe_mk] at h2
    rw [div_mul_cancel₀ _ hl] at h2
    exact Circle.exp_pi_ne_one h2
  have hn1 : ‖(ν x : ℂ)‖ = 1 := Real.eq_one_of_pos_of_log_eq_zero (hnp x) hlog
  apply Units.ext
  rw [e1, hn1]; simp
