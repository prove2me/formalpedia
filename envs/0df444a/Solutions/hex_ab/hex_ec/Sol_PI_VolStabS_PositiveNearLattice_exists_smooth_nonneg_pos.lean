-- Prove2me | solution 1 for PI.VolStabS.PositiveNearLattice.exists_smooth_nonneg_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:31:32.9506+00:00
-- url     : https://prove2.me/submissions/3833fa3e-df01-47d1-8561-66985b200c90

import Mathlib
import Definitions.hex_7a.hex_b5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_VolStabFromSWS
import Definitions.hex_5b.hex_28.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DensInfAll
import Definitions.hex_1f.hex_2c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicLocalCompactness_T2SpaceTensorProductFiniteExtension
import Definitions.hex_29.hex_29.Def_ReciprocityTheory_GeneralLinearIntegers_AlgebraMapIntMemOint
import Definitions.hex_b5.hex_6e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_PosNear
import Theorems.hex_24.hex_4e.Thm_Formalism_L2_SG_Pf_NcWeil_isSmoothCc_of_coord


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabS
open PI.VolStabS.PositiveNearLattice
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub NumberField IsDedekindDomain MeasureTheory PI.VolFromSW
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]
variable [FiniteDimensional F E] {d : ℕ} (b : Module.Basis (Fin d) F E)
namespace PI.VolStabS.PositiveNearLattice
theorem _root_.solution {a M N : ℕ} (e0 : (Fin a → Fin M → Ainf F ⊗[F] E) ≃ₜ (Fin N → ℝ))
    (he0 : ∀ x y, e0 (x + y) = e0 x + e0 y) (x0 : Fin a → Fin M → Ainf F ⊗[F] E) :
    ∃ fi : (Fin a → Fin M → Ainf F ⊗[F] E) → ℝ, Continuous fi ∧ HasCompactSupport fi ∧
      (∀ y, 0 ≤ fi y) ∧ fi x0 ≠ 0 ∧ Formalism.L2.SG.Pf.NcWeil.IsSmoothCc F E (fun Y => (fi Y : ℂ)) := by
  let β : ContDiffBump (e0 x0) := ⟨1, 2, one_pos, one_lt_two⟩
  let eA : (Fin a → Fin M → Ainf F ⊗[F] E) ≃+ (Fin N → ℝ) := { e0.toEquiv with map_add' := he0 }
  have hsupp : HasCompactSupport (fun Y => β (e0 Y)) := β.hasCompactSupport.comp_homeomorph e0
  refine ⟨fun Y => β (e0 Y), β.continuous.comp e0.continuous, hsupp, fun Y => β.nonneg, ?_, ?_⟩
  · exact (β.pos_of_mem_ball (Metric.mem_ball_self β.rOut_pos)).ne'
  · refine Formalism.L2.SG.Pf.NcWeil.isSmoothCc_of_coord _ (hsupp.comp_left Complex.ofReal_zero) eA
      e0.continuous ?_
    have key : (fun Y => ((β (e0 Y) : ℝ) : ℂ)) ∘ eA.symm = fun z => ((β z : ℝ) : ℂ) := by
      funext z
      show ((β (e0 (e0.symm z)) : ℝ) : ℂ) = ((β z : ℝ) : ℂ)
      rw [e0.apply_symm_apply]
    rw [key]
    exact Complex.ofRealCLM.contDiff.comp β.contDiff
end PI.VolStabS.PositiveNearLattice
