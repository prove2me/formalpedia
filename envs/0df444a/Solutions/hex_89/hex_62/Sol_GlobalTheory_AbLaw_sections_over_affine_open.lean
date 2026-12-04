-- Prove2me | solution 1 for GlobalTheory.AbLaw.sections_over_affine_open
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T17:08:31.176889+00:00
-- url     : https://prove2.me/submissions/e246e1d8-81e9-45d2-a2e0-38c8fd619fbf

import Mathlib
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_35.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsIsGenOfUniqueFactorizationMonoid
import Definitions.hex_b3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RestrictPullbackIsoHomAppPullbackSections
import Definitions.hex_06.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsSmulEqMapOfIsCompactOfIsQuasiSeparated
import Definitions.hex_5f.hex_72.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_BijectiveToPushforwardComp
import Definitions.hex_cf.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsLocalizedModuleResBasicOpenOfQcqs
import Theorems.hex_90.hex_fa.Thm_GlobalTheory_AbLaw_SecOn_isLocalizedModule_resBasicOpen_of_qcqs
import Theorems.hex_4c.hex_cc.Thm_GlobalTheory_AbLaw_SecOn_isLocalizedModule_resBasicOpen
import Theorems.hex_72.hex_6f.Thm_GlobalTheory_AbLaw_SecOn_invertible
import Theorems.hex_ab.hex_c9.Thm_GlobalTheory_AbLaw_SecOn_projective
import Theorems.hex_70.hex_01.Thm_GlobalTheory_AbLaw_SecOn_finitePresentation
import Theorems.hex_71.hex_f6.Thm_GlobalTheory_AbLaw_SecOn_flat
import Theorems.hex_b3.hex_de.Thm_GlobalTheory_AbLaw_SecOnR_invertible
import Theorems.hex_81.hex_4b.Thm_GlobalTheory_AbLaw_SecOnR_flat
import Theorems.hex_dd.hex_d4.Thm_GlobalTheory_Descent_finitePresentation
import Theorems.hex_03.hex_77.Thm_GlobalTheory_Descent_flat
import Theorems.hex_97.hex_41.Thm_GlobalTheory_Descent_projective
import Theorems.hex_c5.hex_59.Thm_GlobalTheory_QCoh_Qcqs_isLocalizedModule_resBasicOpen_of_qcqs
import Theorems.hex_c6.hex_59.Thm_GlobalTheory_QCoh_isLocalizedModule_resBasicOpen
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
noncomputable section
open GlobalTheory GlobalTheory.AbLaw
variable {X X' : Scheme.{0}} {R R' : Type} [CommRing R] [CommRing R']
namespace GlobalTheory.AbLaw
theorem _root_.solution {X : Scheme.{0}} {M : LB X} (hM : M.IsLB) :
    (∀ V : X.Opens, IsCompact (V : Set X) → IsQuasiSeparated (V : Set X) → ∀ a : Γ(X, V),
      IsLocalizedModule.Away a (SecOn.resBasicOpen M a)) ∧
    (∀ V : X.Opens, IsAffineOpen V → ∀ a : Γ(X, V),
      IsLocalizedModule.Away a (SecOn.resBasicOpen M a)) ∧
    (∀ V : X.Opens, IsAffineOpen V → Module.Invertible Γ(X, V) (SecOn M V) ∧
      Module.FinitePresentation Γ(X, V) (SecOn M V) ∧ Module.Projective Γ(X, V) (SecOn M V)) ∧
    (∀ (R : Type) [CommRing R] (f : X ⟶ Spec (CommRingCat.of R)), Flat f →
      ∀ V : X.Opens, IsAffineOpen V → Module.Flat R (SecOnR f M V)) ∧
    (∀ (R R' : Type) [CommRing R] [CommRing R'] [Algebra R R'] (X' : Scheme.{0}) (π : X' ⟶ X)
      (f : X ⟶ Spec (CommRingCat.of R)) (f' : X' ⟶ Spec (CommRingCat.of R'))
      (H : IsPullback π f' f (Spec.map (CommRingCat.ofHom (algebraMap R R')))) (V : X.Opens),
      IsAffineOpen V → Function.Bijective (SecOnR.baseChangeHom M H.w V (π ⁻¹ᵁ V) le_rfl)) ∧
    (∀ (R R' : Type) [CommRing R] [CommRing R'] (g : R →+* R') (X' : Scheme.{0}) (π : X' ⟶ X)
      (f : X ⟶ Spec (CommRingCat.of R)) (f' : X' ⟶ Spec (CommRingCat.of R'))
      (H : IsPullback π f' f (Spec.map (CommRingCat.ofHom g)))
      (κ : Type) [LinearOrder κ] [Finite κ] (D : κ → X.Opens),
      (∀ s : Finset κ, s.Nonempty → IsAffineOpen (⨅ i ∈ s, D i)) →
        IsIso (cechLBBaseChange M D H.w)) :=
  ⟨fun _ => SecOn.isLocalizedModule_resBasicOpen_of_qcqs hM,
    fun _ => SecOn.isLocalizedModule_resBasicOpen hM,
    fun _ hV => ⟨SecOn.invertible hM hV, SecOn.finitePresentation hM hV, SecOn.projective hM hV⟩,
    fun _ _ f _ _ hV => SecOnR.flat f hM hV,
    fun _ _ _ _ _ _ _ _ _ H _ hV => SecOnR.baseChangeHom_bijective hM H hV rfl,
    fun _ _ _ _ _ _ _ _ _ H _ _ _ _ hD => isIso_cechLBBaseChange hM H hD⟩
end GlobalTheory.AbLaw
