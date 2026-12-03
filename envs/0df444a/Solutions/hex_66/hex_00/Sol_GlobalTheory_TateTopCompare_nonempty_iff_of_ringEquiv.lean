-- Prove2me | solution 1 for GlobalTheory.TateTopCompare.nonempty_iff_of_ringEquiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T09:05:54.948219+00:00
-- url     : https://prove2.me/submissions/b6840f6d-b6ff-4083-a377-5b2eee4e426a

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_c9.hex_e0.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_TateLocalDualityTopDegree
import Definitions.hex_c9.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteQuotientPow
import Definitions.hex_2f.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TateH2IffAllFiniteExtensions
import Theorems.hex_84.hex_1a.Thm_GlobalTheory_TateTopCompare_nonempty_iff
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_41.hex_a4.Thm_ReciprocityTheory_CA_DepthGE_of_ringEquiv
import Theorems.hex_2c.hex_d9.Thm_ReciprocityTheory_CA_IsCM_of_ringEquiv
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TateTopCompare
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N GlobalTheory.IndefiniteRowSideFullHecke.TateLocalDualityDegreeTwo
variable {G LL O LL' O' M' : Type} [Group G] [TopologicalSpace G] [Field LL] [CommRing O]
  [Algebra O LL] [Field LL'] [CommRing O'] [Algebra O' LL'] [AddCommGroup M'] [Module O' M']
  [TopologicalSpace M'] [DiscreteTopology M'] [IsTopologicalAddGroup M']
  [ContinuousConstSMul O' M']
namespace GlobalTheory.TateTopCompare
theorem _root_.solution (hinj : Function.Injective (algebraMap O LL))
    (hinj' : Function.Injective (algebraMap O' LL')) (φ : LL ≃+* LL')
    (hφ : ∀ x, x ∈ Set.range (algebraMap O LL) ↔ φ x ∈ Set.range (algebraMap O' LL'))
    (T : Submodule O LL) (hT : T = LinearMap.range (Algebra.linearMap O LL))
    (m : LL' →+ M') (hm : Function.Surjective m)
    (hker : ∀ y, m y = 0 ↔ y ∈ Set.range (algebraMap O' LL'))
    (hsmul : ∀ a y, m (algebraMap O' LL' a * y) = a • m y)
    (π : Representation O G (LL ⧸ T)) (ρ : Representation O' G M') (χ : G → LL)
    (hπ : ∀ g x, π g (Submodule.Quotient.mk x) = Submodule.Quotient.mk (χ g * x))
    (hρ : ∀ g y, ρ g (m y) = m (φ (χ g) * y)) :
    Nonempty (ReciprocityTheory.Def.H2 π ⊤ ≃ₗ[O] (LL ⧸ T)) ↔ H2IsoCoefficients ρ := by
  let e₁ := RingEquiv.ofBijective (algebraMap O LL).rangeRestrict
    ⟨fun a b h => hinj (congrArg Subtype.val h), (algebraMap O LL).rangeRestrict_surjective⟩
  let e₂ := RingEquiv.ofBijective (algebraMap O' LL').rangeRestrict
    ⟨fun a b h => hinj' (congrArg Subtype.val h), (algebraMap O' LL').rangeRestrict_surjective⟩
  let e₃ : ↥(algebraMap O LL).range ≃+* ↥(algebraMap O' LL').range :=
    φ.restrict _ _ fun x => hφ x
  let σ : O ≃+* O' := (e₁.trans e₃).trans e₂.symm
  have hσ : ∀ a, algebraMap O' LL' (σ a) = φ (algebraMap O LL a) := fun a =>
    congrArg Subtype.val (e₂.apply_symm_apply (e₃ (e₁ a)))
  clear_value σ
  haveI := RingHomInvPair.of_ringEquiv σ
  haveI := RingHomInvPair.of_ringEquiv_symm σ
  let f : LL →ₛₗ[(σ : O →+* O')] M' :=
    { toFun := fun x => m (φ x)
      map_add' := fun a b => by rw [map_add, map_add]
      map_smul' := fun a x => by
        rw [Algebra.smul_def, map_mul, ← hσ, hsmul]
        rfl }
  have hmem : ∀ x, x ∈ T ↔ f x = 0 := fun x => by
    rw [hT]
    exact (hφ x).trans (hker _).symm
  let q : (LL ⧸ T) →ₛₗ[(σ : O →+* O')] M' := T.liftQ f fun x hx => (hmem x).1 hx
  have hq : ∀ x, q (Submodule.Quotient.mk x) = m (φ x) := fun _ => rfl
  have hqb : Function.Bijective q := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro x hx
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      rw [Submodule.Quotient.mk_eq_zero, hmem]
      exact hx
    · intro y
      obtain ⟨y, rfl⟩ := hm y
      obtain ⟨y, rfl⟩ := φ.surjective y
      exact ⟨Submodule.Quotient.mk y, rfl⟩
  refine nonempty_iff π ρ (LinearEquiv.ofBijective q hqb) ?_
  intro g x
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  change q (π g (Submodule.Quotient.mk x)) = ρ g (q (Submodule.Quotient.mk x))
  rw [hπ, hq, hq, hρ, map_mul]
end GlobalTheory.TateTopCompare
