-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Hypotheses__TDSwap_exists_quot_map_add2e8208c8b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T20:12:56.226613+00:00
-- url     : https://prove2.me/submissions/77735ecd-1844-4137-b101-2101d0ce80a0

import Mathlib
import Definitions.hex_bc.hex_f8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__TotallyDisjointProductIrreducible_1cc3625b64e61d10
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_5b.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SupercuspidalSupportUniqueGL
import Definitions.hex_ff.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsCuspidalSupportIrreducibleSmoothGL
import Definitions.hex_58.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GeometricLemmaCellOneBlockSwapEquiv
import Definitions.hex_a9.hex_85.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CuspidalJacquetSubquotientAtMostOneNonemptyBlock
import Definitions.hex_e2.hex_32.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CuspidalPairIrreducibleProduct
import Definitions.hex_2d.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSubquotientCompMulSingle
import Definitions.hex_e5.hex_50.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PiExteriorTensorSmoothIrreducibleIsIrreducible
import Definitions.hex_70.hex_12.Def_CompanionTheory_AutomorphicTheory_HeckeStandardModules_EqZeroOfCompAt
import Definitions.hex_5a.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_EqOfSubsingletonStep
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_2f.hex_e0.Thm_Formalism_L2_NT_IsTeich_map_zero
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.TDSwap
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL.SupportUnique
variable {G H V Y Y' W₀ W₁ : Type} [Group G] [Group H] [AddCommGroup V] [Module ℂ V] [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup Y'] [Module ℂ Y'] [AddCommGroup W₀] [Module ℂ W₀] [AddCommGroup W₁] [Module ℂ W₁]
namespace GlobalTheory.CompanionTheory.Hypotheses₂.TDSwap
theorem _root_.solution {μ : Representation ℂ G V} {τ : Representation ℂ G Y}
    (A T : Subrepresentation μ) (hT : T = ⊤) (E : (subQuot T A).Equiv τ) :
    ∃ q : μ.IntertwiningMap τ, Function.Surjective q ∧ ∀ v, q v = 0 ↔ v ∈ A.toSubmodule := by
  have hv : ∀ v : V, v ∈ T.toSubmodule := by
    subst hT
    intro v
    exact Submodule.mem_top
  let j : V →ₗ[ℂ] T.toSubmodule := LinearMap.codRestrict T.toSubmodule LinearMap.id hv
  let L : V →ₗ[ℂ] Y := E.toIntertwiningMap.toLinearMap ∘ₗ (Submodule.mkQ _) ∘ₗ j
  have hL : ∀ v, L v = E.toIntertwiningMap (Submodule.Quotient.mk (j v)) := fun v => rfl
  have hint : ∀ (g : G) (v : V), L (μ g v) = τ g (L v) := by
    intro g v
    rw [hL, hL]
    refine Eq.trans ?_ (Representation.IntertwiningMap.isIntertwining _ _ E.toIntertwiningMap g _)
    rfl
  refine ⟨L.intertwiningMap_of_isIntertwiningMap μ τ hint, ?_, ?_⟩
  · intro y
    obtain ⟨w, hw⟩ := Submodule.Quotient.mk_surjective _ (E.symm y)
    refine ⟨(w : V), ?_⟩
    show L w = y
    rw [hL]
    have hj : j w = w := Subtype.ext rfl
    rw [hj, hw]
    exact E.apply_symm_apply y
  · intro v
    show L v = 0 ↔ v ∈ A.toSubmodule
    rw [hL]
    constructor
    · intro h0
      have h1 : (Submodule.Quotient.mk (j v) : T.toSubmodule ⧸ A.toSubmodule.comap T.toSubmodule.subtype) = 0 := by
        rw [← E.symm_apply_apply (Submodule.Quotient.mk (j v))]
        change E.symm (E.toIntertwiningMap (Submodule.Quotient.mk (j v))) = 0
        rw [h0]
        exact map_zero E.symm.toIntertwiningMap
      rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at h1
      exact h1
    · intro h0
      have h1 : (Submodule.Quotient.mk (j v) : T.toSubmodule ⧸ A.toSubmodule.comap T.toSubmodule.subtype) = 0 := by
        rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
        exact h0
      rw [h1]
      exact map_zero E.toIntertwiningMap
end GlobalTheory.CompanionTheory.Hypotheses₂.TDSwap
