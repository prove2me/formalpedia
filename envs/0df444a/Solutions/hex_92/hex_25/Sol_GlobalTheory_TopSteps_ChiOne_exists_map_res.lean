-- Prove2me | solution 1 for GlobalTheory.TopSteps.ChiOne.exists_map_res
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:23:27.497596+00:00
-- url     : https://prove2.me/submissions/0ec87c38-e972-456b-b32d-14cad2c60989

import Mathlib
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_c9.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteQuotientPow
import Definitions.hex_87.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFrobeniusGenDegreeHomToZlStatement
import Definitions.hex_0e.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClsEqHomModInertia
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TopSteps GlobalTheory.TopSteps.ChiOne
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct
open ReciprocityTheory.Def (Z1 H1)
open GlobalTheory.IndefiniteRowSideFullHecke.AdmissibleCharUnramified GlobalTheory.IndefiniteRowSideFullHecke.InvariantsVanishing
variable {G : Type} [Group G] [TopologicalSpace G] {Qp LL O : Type} [Field Qp] [Field LL]
    [Algebra Qp LL] [CommRing O] [Algebra O LL] [TopologicalSpace LL] (Γ : GalData G Qp LL O)
variable {X X' : Type} [AddCommGroup X] [Module O X] [AddCommGroup X'] [Module O X']
theorem solution [IsLocalRing O] {lam : O} (hm : IsLocalRing.maximalIdeal O = Ideal.span {lam})
    (Y : Type) [AddCommGroup Y] [Module O Y] [Finite Y] [Nontrivial Y] :
    ∃ φ : Y →ₗ[O] O ⧸ Ideal.span {lam}, φ ≠ 0 := by
  have hmax : (Ideal.span {lam}).IsMaximal := hm ▸ IsLocalRing.maximalIdeal.isMaximal O
  let _ : Field (O ⧸ Ideal.span {lam}) := Ideal.Quotient.field _
  have hne : (Ideal.span {lam} • ⊤ : Submodule O Y) ≠ ⊤ := by
    intro h
    have hb := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (Ideal.span {lam}) (⊤ : Submodule O Y)
      Module.Finite.fg_top h.ge (by rw [← hm]; exact IsLocalRing.maximalIdeal_le_jacobson ⊥)
    exact top_ne_bot hb
  obtain ⟨y, hy⟩ : ∃ y : Y, y ∉ (Ideal.span {lam} • ⊤ : Submodule O Y) := by
    by_contra hc
    push_neg at hc
    exact hne (eq_top_iff.2 fun y _ => hc y)
  have hq : (Submodule.mkQ (Ideal.span {lam} • ⊤ : Submodule O Y)) y ≠ 0 := by
    rwa [Submodule.mkQ_apply, Ne, Submodule.Quotient.mk_eq_zero]
  obtain ⟨ψ, hψ⟩ := Module.Projective.exists_dual_ne_zero (O ⧸ Ideal.span {lam}) hq
  refine ⟨(ψ.restrictScalars O).comp (Submodule.mkQ _), fun h => hψ ?_⟩
  have := LinearMap.congr_fun h y
  simpa using this
