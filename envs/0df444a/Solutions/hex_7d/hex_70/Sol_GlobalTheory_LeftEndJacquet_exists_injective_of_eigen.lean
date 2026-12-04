-- Prove2me | solution 1 for GlobalTheory.LeftEndJacquet.exists_injective_of_eigen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T10:20:29.66752+00:00
-- url     : https://prove2.me/submissions/83e34dee-1ec6-4f19-b4e3-6f0841bdd441

import Mathlib
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_8f.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_NotInSupportOfSubsingleton
import Definitions.hex_51.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JacquetModuleMapInjectiveOfInjective
import Definitions.hex_5e.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIrreducibleSmoothQuotient
import Definitions.hex_14.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiltrationCentralCharacterIsolateStatement
import Definitions.hex_ac.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacquetMirabolicInductionCharacterStatement
import Definitions.hex_23.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrreducibleRestrictionMirabolic
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_2f.hex_e0.Thm_Formalism_L2_NT_IsTeich_map_zero
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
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
open GlobalTheory.PRep GlobalTheory.SmGL Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.LeftEndJacquet
namespace GlobalTheory.LeftEndJacquet
theorem _root_.solution : ∀ {G V V₂ X X₂ : Type} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup V₂] [Module ℂ V₂]
    [AddCommGroup X] [Module ℂ X] [AddCommGroup X₂] [Module ℂ X₂]
    (ρ : Representation ℂ G V) (ρ₂ : Representation ℂ G V₂) (σ : Representation ℂ G X)
    (σ₂ : Representation ℂ G X₂) (z : G), (∀ g, g * z = z * g) → ∀ (a : ℂ) (p : ρ.IntertwiningMap σ),
    (∀ y, ∃ v, ρ z v = a • v ∧ p v = y) → (∀ v, ρ z v = a • v → p v = 0 → v = 0) →
    ∀ (ι : ρ.IntertwiningMap ρ₂), Function.Injective ι → ∀ (p₂ : ρ₂.IntertwiningMap σ₂),
    (∀ v, ρ₂ z v = a • v → p₂ v = 0 → v = 0) → ∃ φ : σ.IntertwiningMap σ₂, Function.Injective φ := by
  intro G V V₂ X X₂ _ _ _ _ _ _ _ _ _ ρ ρ₂ σ σ₂ z hz a p hp hpi ι hι p₂ hp₂
  have pint : ∀ g v, p (ρ g v) = σ g (p v) := fun g v => LinearMap.congr_fun (p.isIntertwining' g) v
  have iint : ∀ g v, ι (ρ g v) = ρ₂ g (ι v) := fun g v => LinearMap.congr_fun (ι.isIntertwining' g) v
  have p2int : ∀ g v, p₂ (ρ₂ g v) = σ₂ g (p₂ v) := fun g v => LinearMap.congr_fun (p₂.isIntertwining' g) v
  let s : X → V := fun y => Classical.choose (hp y)
  have hs1 : ∀ y, ρ z (s y) = a • s y := fun y => (Classical.choose_spec (hp y)).1
  have hs2 : ∀ y, p (s y) = y := fun y => (Classical.choose_spec (hp y)).2
  have uniq : ∀ y v, ρ z v = a • v → p v = y → s y = v := by
    intro y v hv hpv
    have h := hpi (s y - v) (by rw [map_sub, hs1, hv, smul_sub]) (by rw [map_sub, hs2, hpv, sub_self])
    exact sub_eq_zero.1 h
  let sL : X →ₗ[ℂ] V :=
    { toFun := s
      map_add' := fun x y => (uniq (x + y) (s x + s y) (by rw [map_add, hs1, hs1, smul_add])
        (by rw [map_add, hs2, hs2])).trans rfl
      map_smul' := fun c x => uniq (c • x) (c • s x) (by rw [map_smul, hs1, smul_comm])
        (by rw [map_smul, hs2]) }
  have sint : ∀ g y, s (σ g y) = ρ g (s y) := by
    intro g y
    refine uniq _ _ ?_ (by rw [pint, hs2])
    rw [← Module.End.mul_apply, ← map_mul, ← hz, map_mul, Module.End.mul_apply, hs1, map_smul]
  let F : X →ₗ[ℂ] X₂ := p₂.toLinearMap ∘ₗ ι.toLinearMap ∘ₗ sL
  refine ⟨⟨F, fun g => LinearMap.ext fun y => ?_⟩, fun y y' hyy => ?_⟩
  · show p₂ (ι (s (σ g y))) = σ₂ g (p₂ (ι (s y)))
    rw [sint, iint, p2int]
  · have hF : ∀ y, F y = p₂ (ι (s y)) := fun y => rfl
    have h0 : F (y - y') = 0 := by rw [map_sub, sub_eq_zero]; exact hyy
    have he : ρ₂ z (ι (s (y - y'))) = a • ι (s (y - y')) := by rw [← iint, hs1, map_smul]
    have h1 := hp₂ _ he (by rw [← hF]; exact h0)
    have h2 : s (y - y') = 0 := hι (h1.trans (map_zero ι).symm)
    have h3 : y - y' = 0 := by rw [← hs2 (y - y'), h2, map_zero]
    exact sub_eq_zero.1 h3
end GlobalTheory.LeftEndJacquet
