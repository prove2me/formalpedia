-- Prove2me | solution 1 for GlobalTheory.GKPort.Closure.casimir_mem_vIso
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:53:05.702362+00:00
-- url     : https://prove2.me/submissions/4ecf0db8-c8cf-4228-985c-24ba0fb8d717

import Mathlib
import Definitions.hex_d8.hex_14.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IsIrrKSubOfIsKTypeOf
import Definitions.hex_ae.hex_58.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IsAdmissibleSubOfFiniteDimensional
import Definitions.hex_77.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DifferentiableAtOrbit
import Definitions.hex_6a.hex_77.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntertwinerOfKFiniteVectors
import Definitions.hex_b2.hex_81.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GlRelationsOnKFiniteVectors
import Definitions.hex_9d.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothVectorsUnitaryRepStableConjSkewAdjoint
import Definitions.hex_68.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HarishChandraModulesIndefiniteUnitaryGroup
import Definitions.hex_a3.hex_eb.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_Closure
import Definitions.hex_c7.hex_5b.Def_Formalism_LocalToGlobal_IndefiniteReal_SmExpSmulContDiff
import Definitions.hex_4a.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfinitesimalEquivalenceUnitaryGroupPQ
import Theorems.hex_43.hex_38.Thm_GlobalTheory_Dec_FormF_rangeType
import Theorems.hex_79.hex_ab.Thm_GlobalTheory_GKPort_Closure_casimir_kequiv
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.GKModule GlobalTheory.GKLie
open GlobalTheory.SmoothGlob (lieSet)
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.GKPort GlobalTheory.GKPort.Closure
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {ρ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {V : Submodule ℂ H}
theorem solution (hρ : Formalism.QuantumDeterminants.IsCRepOn (UJset ε) ρ) (hV : IsGKSub ε ρ V) (Λ : Fin n → ℝ)
    (x : V) (hx : (x : H) ∈ vIso ε ρ V Λ) :
    ((ReciprocityTheory.ChartRestriction.DS.casimir (vE hρ hV) x : V) : H) ∈ vIso ε ρ V Λ := by
  set C : Module.End ℂ V := ReciprocityTheory.ChartRestriction.DS.casimir (vE hρ hV) with hC
  let P : Submodule ℂ V := (vIso ε ρ V Λ).comap (V.subtype ∘ₗ C)
  have hle : vIso ε ρ V Λ ≤ P.map V.subtype := by
    refine sSup_le ?_
    rintro S ⟨hSV, hS⟩ y hy
    refine ⟨⟨y, hSV hy⟩, ?_, rfl⟩
    haveI := hS.1
    let ι : S →ₗ[ℂ] V := Submodule.inclusion hSV
    let T : S →L[ℂ] H := LinearMap.toContinuousLinearMap (V.subtype ∘ₗ C ∘ₗ ι)
    have hT : ∀ s : S, T s = ((C (ι s) : V) : H) := fun _ => rfl
    show ((C ⟨y, hSV hy⟩ : V) : H) ∈ vIso ε ρ V Λ
    have hy' : ((C ⟨y, hSV hy⟩ : V) : H) = T ⟨y, hy⟩ := rfl
    rw [hy']
    by_cases h0 : T = 0
    · rw [h0]; simp
    · have hty := GlobalTheory.Dec.FormF.rangeType n ε Λ H ρ S H ρ T hS (fun k hk a b hab => by
        rw [hT, hT]
        exact casimir_kequiv hρ hV hk (ι a) (ι b) hab) h0
      have hle : LinearMap.range (T : S →ₗ[ℂ] H) ≤ V := by
        rintro _ ⟨s, rfl⟩
        exact (C (ι s)).2
      exact le_sSup (s := {S : Submodule ℂ H | S ≤ V ∧ IsKTypeOf ε ρ Λ S}) ⟨hle, hty⟩ ⟨_, rfl⟩
  obtain ⟨x', hx', he⟩ := hle hx
  have : x' = x := Subtype.ext he
  subst this
  exact hx'
