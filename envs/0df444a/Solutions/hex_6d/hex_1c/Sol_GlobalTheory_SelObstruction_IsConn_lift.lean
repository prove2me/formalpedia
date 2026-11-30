-- Prove2me | solution 1 for GlobalTheory.SelObstruction.IsConn.lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T11:10:59.737851+00:00
-- url     : https://prove2.me/submissions/8af9a5d3-70d1-4834-8c71-dd833bf3d190

import Mathlib
import Definitions.hex_27.hex_52.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_H1MapSubgroup
import Definitions.hex_27.hex_21.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNineTermTransgressionZeroApply_433ca0b5d42a991a
import Definitions.hex_21.hex_6c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CohDimTwoLocalOfLocalFiniteness_b2c2e165733ad400
import Definitions.hex_6b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousCycMod_abd9886c27059cc0
import Definitions.hex_ab.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalConditionAboveLCoeffMapFunctorial
import Definitions.hex_5f.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalConditionAboveLSaturatedOfSelmerSetup
import Definitions.hex_79.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SelmerFunctorLeftExactTorsionCoefficients
import Definitions.hex_48.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RepOnEqOfEqOne
import Definitions.hex_ff.hex_68.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GlobalEulerChar
import Definitions.hex_82.hex_51.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptySubquotEquiv
import Definitions.hex_37.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_H0TwDualEqZero
import Definitions.hex_03.hex_78.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SelAllLeInf
import Definitions.hex_bd.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfComm
import Definitions.hex_52.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalDegreeSum
import Definitions.hex_79.hex_30.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SelmerObstructionLeResidualSelmerSimpleExtension
import Theorems.hex_9a.hex_bd.Thm_GlobalTheory_SelObstruction_IsConn_sub

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.Published
open GlobalTheory GlobalTheory.SelObstruction
open GlobalTheory.SelLeftExact
variable {R Γ M' M M'' : Type} [CommRing R] [Group Γ] [TopologicalSpace Γ]
  [AddCommGroup M'] [Module R M'] [TopologicalSpace M'] [DiscreteTopology M']
  [AddCommGroup M] [Module R M] [TopologicalSpace M] [DiscreteTopology M]
  [AddCommGroup M''] [Module R M''] [TopologicalSpace M''] [DiscreteTopology M'']
  (ρ' : Representation R Γ M') (ρ : Representation R Γ M) (ρ'' : Representation R Γ M'')
  (u : M' →ₗ[R] M) (w : M →ₗ[R] M'')
variable {ρ' ρ ρ'' u w}
variable (hu : ∀ g m, u (ρ' g m) = ρ g (u m)) (hw : ∀ g m, w (ρ g m) = ρ'' g (w m))
  (hinj : Function.Injective u) (hex : Function.Exact u w) (hsurj : Function.Surjective w) (hc : ContAction ρ)
include hu hex
namespace GlobalTheory.SelObstruction
namespace IsConn
theorem _root_.solution {x : H1 ρ''} (h : IsConn ρ' ρ ρ'' u w x 0) :
    ∃ a, mapH1 ρ ρ'' w continuous_of_discreteTopology hw a = x := by
  obtain ⟨z, c, t, hc, rfl, h1, h2, h3⟩ := h
  obtain ⟨c', hc', e⟩ := (separated_dvr_second_cohomology_mem ρ' t.1).1 ((Submodule.Quotient.mk_eq_zero ((B2 ρ').comap (Z2 ρ').subtype)).1 h3)
  refine ⟨Submodule.Quotient.mk ⟨fun g => c g - u (c' g),
    hc.sub ((continuous_of_discreteTopology (f := u)).comp hc'), fun g h => ?_⟩, ?_⟩
  · have e1 := h2 (g, h)
    have e2 : t.1 (g, h) = _ := (congrFun e (g, h)).symm
    rw [e2, d1_apply, d1_apply, map_add, map_sub, hu] at e1
    change c (g * h) - u (c' (g * h)) = c g - u (c' g) + ρ g (c h - u (c' h))
    rw [map_sub]
    rw [← sub_eq_zero] at e1 ⊢
    rw [← e1]
    abel
  · refine congrArg Submodule.Quotient.mk (Subtype.ext (funext fun g => ?_))
    change w (c g - u (c' g)) = _
    rw [map_sub, hex.apply_apply_eq_zero, sub_zero, h1]
end IsConn
end GlobalTheory.SelObstruction
