-- Prove2me | solution 1 for GlobalTheory.GKPort.Closure.rep_mem_closure_of_vIso
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T00:02:51.024665+00:00
-- url     : https://prove2.me/submissions/f4482047-9e4d-46c8-9eac-46a1235684e8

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
import Theorems.hex_79.hex_ab.Thm_GlobalTheory_GKPort_Closure_casimir_kequiv
import Theorems.hex_5d.hex_df.Thm_GlobalTheory_GKPort_Closure_casimir_mem_vIso
import Theorems.hex_43.hex_8b.Thm_GlobalTheory_GKPort_Closure_casimir_symm
import Theorems.hex_6c.hex_be.Thm_GlobalTheory_GKPort_Closure_isDerivedOn_vE
import Theorems.hex_70.hex_08.Thm_GlobalTheory_GKPort_Closure_vIso_kStable
import Theorems.hex_cf.hex_0c.Thm_GlobalTheory_GKPort_Closure_vIso_le
import Theorems.hex_f5.hex_79.Thm_ReciprocityTheory_ChartRestriction_DS_closure_genSub_stable
import Theorems.hex_78.hex_d8.Thm_ReciprocityTheory_ChartRestriction_DS_isKStableSub_of_kStable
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
theorem solution [CompleteSpace H] (hU : IsURepOn (UJset ε) ρ) (hV : IsGKSub ε ρ V)
    (hA : IsAdmissibleSub ε ρ V) (Λ : Fin n → ℝ) {g : Matrix (Fin n) (Fin n) ℂ} (hg : g ∈ UJset ε) {x : H}
    (hx : x ∈ vIso ε ρ V Λ) : ρ g x ∈ V.topologicalClosure := by
  classical
  have hD := isDerivedOn_vE hU.1 hV
  set C : Module.End ℂ V := ReciprocityTheory.ChartRestriction.DS.casimir (vE hU.1 hV) with hC
  let A' : Submodule ℂ V := (vIso ε ρ V Λ).comap V.subtype
  haveI hfin : FiniteDimensional ℂ (vIso ε ρ V Λ) := hA Λ
  haveI : FiniteDimensional ℂ A' := by
    have e := Submodule.equivMapOfInjective V.subtype Subtype.val_injective A'
    have : FiniteDimensional ℂ (A'.map V.subtype) :=
      Submodule.finiteDimensional_of_le (Submodule.map_comap_le _ _)
    exact LinearEquiv.finiteDimensional e.symm
  have hCA : ∀ y ∈ A', C y ∈ A' := fun y hy => casimir_mem_vIso hU.1 hV Λ y hy
  let T : Module.End ℂ A' := C.restrict hCA
  have hT : T.IsSymmetric := fun a b => casimir_symm hU hV a.1 b.1
  have htop : (⨆ μ, Module.End.eigenspace T μ) = ⊤ := by
    have := hT.orthogonalComplement_iSup_eigenspaces_eq_bot
    exact Submodule.orthogonal_eq_bot_iff.1 this
  have main : ∀ y : A', ρ g ((y : V) : H) ∈ V.topologicalClosure := by
    intro y
    have hy : y ∈ ⨆ μ, Module.End.eigenspace T μ := by rw [htop]; trivial
    refine Submodule.iSup_induction _ (motive := fun y : A' => ρ g ((y : V) : H) ∈ V.topologicalClosure) hy
      (fun μ z hz => ?_) (by simp) (fun a b ha hb => by
        simpa only [Submodule.coe_add, map_add] using add_mem ha hb)
    by_cases hz0 : z = 0
    · simp [hz0]
    have hreal : (starRingEnd ℂ) μ = μ :=
      hT.conj_eigenvalue_eq_self (Module.End.hasEigenvalue_of_hasEigenvector ⟨hz, hz0⟩)
    obtain ⟨c, rfl⟩ : ∃ c : ℝ, (c : ℂ) = μ := ⟨μ.re, (Complex.conj_eq_iff_real.1 hreal).choose_spec ▸ by simp⟩
    let W : Submodule ℂ V := (Module.End.eigenspace T (c : ℂ)).map A'.subtype
    have hWf : FiniteDimensional ℂ W := inferInstance
    have hWc : ∀ v ∈ W, ReciprocityTheory.ChartRestriction.DS.casimir (vE hU.1 hV) v = (c : ℂ) • v := by
      rintro _ ⟨u, hu, rfl⟩
      have := Module.End.mem_eigenspace_iff.1 hu
      exact congrArg Subtype.val this
    have hWK : ∀ k ∈ ReciprocityTheory.ChartRestriction.DS.Kset ε, ∀ v ∈ W, ∃ w ∈ W, (w : H) = ρ k v := by
      rintro k hk _ ⟨u, hu, rfl⟩
      have hkV : ρ k ((u : V) : H) ∈ V := hV.kStable k hk _ (u : V).2
      have hkA : (⟨_, hkV⟩ : V) ∈ A' := vIso_kStable Λ k hk _ u.2
      refine ⟨⟨_, hkV⟩, ⟨⟨_, hkA⟩, ?_, rfl⟩, rfl⟩
      refine Module.End.mem_eigenspace_iff.2 (Subtype.ext (Subtype.ext ?_))
      have h1 := casimir_kequiv hU.1 hV hk (u : V) ⟨_, hkV⟩ rfl
      have h2 := Module.End.mem_eigenspace_iff.1 hu
      have h3 : ReciprocityTheory.ChartRestriction.DS.casimir (vE hU.1 hV) (u : V) = (c : ℂ) • (u : V) := congrArg Subtype.val h2
      rw [h3] at h1
      show ((C ⟨_, hkV⟩ : V) : H) = (c : ℂ) • ρ k ((u : V) : H)
      rw [hC, h1]
      exact (ρ k).map_smul _ _
    have hWst := ReciprocityTheory.ChartRestriction.DS.isKStableSub_of_kStable hU hD W hWf hWK
    have hz' := ReciprocityTheory.ChartRestriction.DS.closure_genSub_stable hU hD hWf hWst hWc g hg ((z : V) : H)
      (Submodule.le_topologicalClosure _ ⟨(z : V), (le_sInf fun _ hT' => hT'.1 :
        W ≤ ReciprocityTheory.ChartRestriction.DS.genSub (vE hU.1 hV) W) ⟨z, hz, rfl⟩, rfl⟩)
    exact Submodule.topologicalClosure_mono (Submodule.map_subtype_le _ _) hz'
  exact main ⟨⟨x, vIso_le Λ hx⟩, hx⟩
