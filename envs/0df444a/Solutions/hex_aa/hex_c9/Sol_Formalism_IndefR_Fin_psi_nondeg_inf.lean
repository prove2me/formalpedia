-- Prove2me | solution 1 for Formalism.IndefR.Fin.psi_nondeg_inf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T00:55:52.144401+00:00
-- url     : https://prove2.me/submissions/1a6c1bd4-c30e-49c7-9989-9dfa1fcdadfb

import Definitions.hex_3f.hex_97.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IntegrableOnOfPeriodic
import Definitions.hex_30.hex_87.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_InfFam
import Definitions.hex_89.hex_6c.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_EqZeroOfMemFactorial
import Definitions.hex_92.hex_56.Def_Formalism_LocalToGlobal_IndefiniteReal_PHeisThC
import Definitions.hex_28.hex_5f.Def_ReciprocityTheory_AdeleApproximation_AdeleIntA
import Definitions.hex_f9.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegerSubgroupIntersection_IsOpenIntSub
import Definitions.hex_60.hex_70.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegerSubgroupIntersection_Imports
import Definitions.hex_a5.hex_2a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegerSubgroupIntersection_IntInterAlt
import Definitions.hex_d3.hex_d6.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_CharStd
import Theorems.hex_d3.hex_51.Thm_Formalism_IndefR_Fin_psi_inf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
  IsDedekindDomain NumberField Topology NumberField.InfinitePlace.Completion
open scoped TensorProduct ComplexConjugate
open Formalism Formalism.IndefR Formalism.IndefR.Fin
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ}
namespace Formalism.IndefR.Fin
theorem _root_.solution (hψ : IsStdChar D ψ (-1)) (a : Ainf D.host.F)
    (h : ∀ s : Ainf D.host.F, ψ (pairA D.host.F (a * s) 0) = 1) : a = 0 := by
  classical
  funext w
  by_contra hne
  obtain ⟨τ0, rfl⟩ : ∃ τ0, Eqv.plW D τ0 = w := ⟨_, Eqv.plW_symm D w⟩
  have hinj : Function.Injective (Eqv.plW D) := by
    intro τ τ' h'
    rw [Eqv.plW_eq_tauPl, Eqv.plW_eq_tauPl] at h'
    exact (Formalism.L2.Host.tauPl D).injective h'
  let s : Ainf D.host.F := Pi.single (Eqv.plW D τ0) ((a (Eqv.plW D τ0))⁻¹ * 2⁻¹)
  have hs := h s
  rw [psi_inf hψ] at hs
  have hsum : ∑ τ, Eqv.gW D (Eqv.plW D τ) (a * s) = 2⁻¹ := by
    rw [Finset.sum_eq_single τ0]
    · rw [map_mul, Eqv.gW_apply, Eqv.gW_apply,
        show s (Eqv.plW D τ0) = (a (Eqv.plW D τ0))⁻¹ * 2⁻¹ from Pi.single_eq_same _ _,
        ← map_mul, mul_inv_cancel_left₀ hne, map_inv₀, map_ofNat]
    · intro τ _ hτ
      rw [map_mul, Eqv.gW_apply, Eqv.gW_apply,
        show s (Eqv.plW D τ) = 0 from Pi.single_eq_of_ne (hinj.ne hτ) _, map_zero, mul_zero]
    · intro h0
      exact absurd (Finset.mem_univ τ0) h0
  rw [hsum] at hs
  have he : Complex.exp (-(2 * Real.pi * Complex.I * 2⁻¹)) = -1 := by
    rw [show -(2 * Real.pi * Complex.I * 2⁻¹ : ℂ) = -(Real.pi * Complex.I) by ring, Complex.exp_neg,
      Complex.exp_pi_mul_I]
    norm_num
  rw [he] at hs
  norm_num at hs
end Formalism.IndefR.Fin
