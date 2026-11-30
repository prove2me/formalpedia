-- Prove2me | solution 1 for GlobalTheory.DualPairFormula.exists_transport_cond
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T00:52:18.299361+00:00
-- url     : https://prove2.me/submissions/f46f885f-ed6b-4bb4-a1a5-426f15c3d3d2

import Mathlib
import Definitions.hex_b8.hex_27.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GreenbergWilesTotallyComplex
import Definitions.hex_4b.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SelAllEquivSel
import Definitions.hex_1c.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteFieldExistsTraceFormDualBasesPowOne
import Definitions.hex_cc.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsFCocIff
import Definitions.hex_ce.hex_15.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsDualDualRep
import Definitions.hex_27.hex_21.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNineTermTransgressionZeroApply_433ca0b5d42a991a
import Definitions.hex_21.hex_6c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CohDimTwoLocalOfLocalFiniteness_b2c2e165733ad400
import Definitions.hex_6b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousCycMod_abd9886c27059cc0
import Definitions.hex_75.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CardDualZmodModuleEqCard
import Definitions.hex_bd.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalDualityFiniteDiscreteModules
import Theorems.hex_3b.hex_71.Thm_GlobalTheory_DualPairFormula_exists_H1_equiv_of_equivariant_equiv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.Published GlobalTheory.ResSel GlobalTheory.ResDual
open GlobalTheory GlobalTheory.DualPairFormula
namespace GlobalTheory.DualPairFormula
theorem _root_.solution {R : Type} [CommRing R] {n : ℕ} {D : Type} [Group D]
    [TopologicalSpace D] {M : Type} [AddCommGroup M] [Module R M] [TopologicalSpace M]
    [DiscreteTopology M] {M' : Type} [AddCommGroup M'] [Module (ZMod n) M'] [TopologicalSpace M']
    [DiscreteTopology M'] (ρ : Representation R D M) (ρ' : Representation (ZMod n) D M')
    (e : M ≃+ M') (he : ∀ g m, e (ρ g m) = ρ' g (e m)) (L : Submodule R (H1 ρ)) :
    ∃ L' : Submodule (ZMod n) (H1 ρ'), Nat.card L' = Nat.card L ∧ ∀ (z : Z1 ρ) (z' : Z1 ρ'),
      (∀ g, z'.1 g = e (z.1 g)) → (Submodule.Quotient.mk z ∈ L ↔ Submodule.Quotient.mk z' ∈ L') := by
  obtain ⟨T, hT⟩ := exists_H1_equiv_of_equivariant_equiv ρ ρ' e he
  refine ⟨AddSubgroup.toZModSubmodule n (L.toAddSubgroup.comap T.symm.toAddMonoidHom), ?_,
    fun z z' h => ?_⟩
  · exact Nat.card_congr (T.symm.toEquiv.subtypeEquiv fun _ => Iff.rfl)
  · rw [← hT z z' h]
    change _ ↔ T.symm (T _) ∈ L
    rw [T.symm_apply_apply]
end GlobalTheory.DualPairFormula
