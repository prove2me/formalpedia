-- Prove2me | solution 1 for GlobalTheory.FieldTransport.nonempty_equiv_parInd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T07:42:03.062479+00:00
-- url     : https://prove2.me/submissions/e6902c87-471b-462b-9b03-57608c152caf

import Mathlib
import Definitions.hex_ff.hex_16.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_Langlands
import Definitions.hex_15.hex_a7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LocalLanglandsExists_8b8d22b5931339c7
import Definitions.hex_bd.hex_2c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DepthZeroCuspidalLL_1bce63c678141676
import Definitions.hex_dc.hex_94.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LocalConverseGL_414189254d607d2a
import Definitions.hex_8b.hex_b1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LanglandsExhaustionGL_80d5d41743c10de7
import Definitions.hex_37.hex_14.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DepthZeroInduction_aa5ea5fdca2dd31e
import Definitions.hex_72.hex_8a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BrauerDegreeZero_fefd58e19a2fa426
import Definitions.hex_84.hex_bd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LanglandsMultisegments_3817ea712472a9cc
import Definitions.hex_bb.hex_07.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StandardCosocleGL_b40d423be58a90da
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_71.hex_bd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ChevalleyUnits_44a913e24a17d21a
import Definitions.hex_22.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousRingEquivLocalFieldPreservesValuationStatement
import Definitions.hex_b4.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TransportKeepsProductsCosocles
import Theorems.hex_b8.hex_c8.Thm_GlobalTheory_FieldTransport_leviMap_symm_leviMap
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ValuativeRel Matrix Polynomial Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.Published
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.FieldTransport
variable {k k' : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [Field k'] [ValuativeRel k'] [TopologicalSpace k'] [IsNonarchimedeanLocalField k']
  {α n : Type} {m : α → Type} [Fintype α] [LinearOrder α] [∀ a, Fintype (m a)] [∀ a, DecidableEq (m a)]
  [Fintype n] [DecidableEq n] {W : Type} [AddCommGroup W] [Module ℂ W]
namespace GlobalTheory.FieldTransport
theorem _root_.solution (e : (Σ a, m a) ≃ n) (j : k ≃+* k') (hj : Continuous j) (hj' : Continuous j.symm)
    (habs : ∀ (s : ℂ) (x : k'ˣ), absPow k s (Units.map (j.symm : k' →+* k).toMonoidHom x) = absPow k' s x)
    (habs' : ∀ (s : ℂ) (x : kˣ), absPow k' s (Units.map (j : k →+* k').toMonoidHom x) = absPow k s x)
    {ρ : Representation ℂ (Levi k m) W} {ρ' : Representation ℂ (Levi k' m) W}
    (hρ : ∀ h, ρ' h = ρ (leviMap (j.symm : k' →+* k) h)) :
    Nonempty ((parInd e ρ).Equiv (pull (parInd e ρ') (GeneralLinearGroup.map (j : k →+* k')))) := by
  have hρ' : ∀ h, ρ h = ρ' (leviMap (j.symm.symm : k →+* k') h) := fun h => by
    rw [hρ]
    exact congrArg ρ (leviMap_symm_leviMap j h).symm
  let Φ : (parInd e ρ).IntertwiningMap (pull (parInd e ρ') (GeneralLinearGroup.map (j : k →+* k'))) :=
    ⟨{ toFun := indFun e j hj' habs hρ
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl }, fun g => LinearMap.ext fun f => Subtype.ext (Subtype.ext (funext fun x => by
      show f.1.1 (GeneralLinearGroup.map (j.symm : k' →+* k) x * g) =
        f.1.1 (GeneralLinearGroup.map (j.symm : k' →+* k) (x * GeneralLinearGroup.map (j : k →+* k') g))
      rw [map_mul, glMap_symm_glMap]))⟩
  refine ⟨equivOfBijective Φ ⟨fun f f' h => Subtype.ext (Subtype.ext (funext fun g => ?_)), fun F => ?_⟩⟩
  · have h2 : f.1.1 (GeneralLinearGroup.map (j.symm : k' →+* k) (GeneralLinearGroup.map (j : k →+* k') g)) =
        f'.1.1 (GeneralLinearGroup.map (j.symm : k' →+* k) (GeneralLinearGroup.map (j : k →+* k') g)) :=
      congrFun (congrArg (fun F : IndSp e ρ' => F.1.1) h) _
    rwa [glMap_symm_glMap] at h2
  · refine ⟨indFun (k := k') (k' := k) e j.symm hj habs' hρ' F, Subtype.ext (Subtype.ext (funext fun x => ?_))⟩
    show F.1.1 (GeneralLinearGroup.map (j.symm.symm : k →+* k') (GeneralLinearGroup.map (j.symm : k' →+* k) x)) = F.1.1 x
    rw [glMap_symm_glMap]
end GlobalTheory.FieldTransport
