-- Prove2me | solution 1 for GlobalTheory.CM.FamCompare.typings_agree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T15:35:17.788551+00:00
-- url     : https://prove2.me/submissions/aee46572-7d03-4f93-ae0e-ad86572b5eb9

import Mathlib
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_31.hex_f5.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_EllipticFibrePrincipalData
import Definitions.hex_4a.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsKroneckerCharIff
import Definitions.hex_56.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsEtaMeanOfIsKroneckerChar
import Definitions.hex_3a.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsConjAction
import Definitions.hex_9a.hex_24.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniformisationOfPoint
import Definitions.hex_24.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_T2SpacePtsOverOfIsSeparated
import Definitions.hex_72.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsDerivAt0NotIsDerivAlong
import Definitions.hex_78.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PrincipalRootReZeroImSq
import Theorems.hex_f3.hex_66.Thm_GlobalTheory_CM_FamCompare_isKroneckerChar_iff
import Theorems.hex_35.hex_ca.Thm_GlobalTheory_CM_FamCompare_logOm_eq
import Theorems.hex_bc.hex_27.Thm_GlobalTheory_CM_FamCompare_ellMap_iff
import Theorems.hex_9a.hex_9b.Thm_GlobalTheory_CM_FamCompare_isPrincipalAt_iff
import Theorems.hex_da.hex_a3.Thm_GlobalTheory_CM_FamCompare_hasPeriod_iff
import Theorems.hex_9e.hex_92.Thm_GlobalTheory_CM_FamCompare_hasPeriod_logOm_iff
import Theorems.hex_68.hex_a9.Thm_GlobalTheory_CM_FamCompare_isKForm_iff
import Theorems.hex_c1.hex_0b.Thm_GlobalTheory_CM_FamCompare_isFam_iff
import Theorems.hex_0c.hex_71.Thm_GlobalTheory_CM_FamCompare_isFam_conj_iff
import Theorems.hex_0a.hex_3e.Thm_GlobalTheory_CM_FamCompare_isExp_iff
import Theorems.hex_9f.hex_a7.Thm_GlobalTheory_CM_FamCompare_isThetaDeg_iff
import Theorems.hex_81.hex_49.Thm_GlobalTheory_CM_FamCompare_isThetaDeg_key_iff
import Theorems.hex_95.hex_8f.Thm_GlobalTheory_CM_FamCompare_exists_bound
import Theorems.hex_21.hex_4d.Thm_GlobalTheory_CM_FamCompare_isLatData_iff
import Theorems.hex_26.hex_7c.Thm_GlobalTheory_CM_Compare_ellMap_iff
import Theorems.hex_8d.hex_55.Thm_GlobalTheory_CM_Compare_hasPeriod_iff
import Theorems.hex_5a.hex_15.Thm_GlobalTheory_CM_Compare_isExp_iff
import Theorems.hex_e4.hex_f3.Thm_GlobalTheory_CM_Compare_isFam_iff
import Theorems.hex_75.hex_b1.Thm_GlobalTheory_CM_Compare_isKroneckerChar_iff
import Theorems.hex_01.hex_ef.Thm_GlobalTheory_CM_Compare_isPrincipalAt_iff
import Theorems.hex_f6.hex_16.Thm_GlobalTheory_CM_Compare_isThetaDeg_iff
import Theorems.hex_e7.hex_39.Thm_GlobalTheory_CM_Compare_logOm_eq
import Theorems.hex_34.hex_01.Thm_GlobalTheory_CM_Compare_ontoAt_iff
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj ComplexConjugate
noncomputable section
open GlobalTheory GlobalTheory.CM GlobalTheory.CM.FamCompare
open GlobalTheory.IndefiniteRowSideFullHecke
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
namespace GlobalTheory.CM.FamCompare
theorem _root_.solution (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) :
    (∀ χ : DirichletCharacter ℂ H.d, (IsKroneckerChar χ ↔ χ = EllipticFibrePrincipalData.chi H) ∧
      (IsKroneckerChar χ → logOm E χ = (EllipticFibrePrincipalData.logOm H : ℝ))) ∧
    (∀ (R R' : Type) [CommRing R] [CommRing R'] (ω : R) (ω' : R') (C' : Ell H R' ω') (C : Ell H R ω) (f : R →+* R')
      (φ : C'.P.A.left ⟶ C.P.A.left), EllMap C' C f φ ↔ EllipticFibrePrincipalData.IsEllFibre f C C' φ) ∧
    (∀ (R : Type) [CommRing R] (ω : R) (C : Ell H R ω) (s : R →+* ℂ), C.IsPrincipalAt s ↔ EllipticFibrePrincipalData.IsPrincipalAt C s) ∧
    (∀ (M : Type) [Field M] [NumberField M] (ω : 𝓞 M) (C : Ell H (𝓞 M) ω),
      (∀ x, C.HasPeriod x ↔ EllipticFibrePrincipalData.IsLogPeriod C x) ∧
      ∀ (χ : DirichletCharacter ℂ H.d) (K : Type) [Field K] [NumberField K], IsKroneckerChar χ →
        Module.finrank ℚ K = 2 → discr K = -H.d → (C.HasPeriod (logOm K χ).re ↔ EllipticFibrePrincipalData.HasPeriod C)) ∧
    (∀ (R : Type) [CommRing R] (ω : R) (C : Ell H R ω) (T : PAT H (Sp R)) (D : Datum H) (L : Submodule (𝓞 E) D.La)
      (φ : L → (C.P.A ⟶ T.t.G)) (ε : ℤˣ) (h : D.La → D.La → OK H), (IsKForm D ε h ↔ h = EllipticFibrePrincipalData.kForm D ε true) ∧
      (IsKForm D ε h → (IsFam C T h L φ ↔ EllipticFibrePrincipalData.IsHomFam C T.t L ε true φ) ∧
        (IsFam (conjEll C) T h L φ ↔ EllipticFibrePrincipalData.IsHomFam C T.t L ε false φ))) ∧
    (∀ (S : Scheme.{0}) (I : Type) [Fintype I] (B : I → Over S) [∀ i, GrpObj (B i)] (A : Over S) [GrpObj A]
      [IsCommMonObj A] (φ : ∀ i, B i ⟶ A), (∀ i, IsMonHom (φ i)) → ∀ (k : Type) [Field k] (t : Sp k ⟶ S),
      OntoAt φ t ↔ ∀ y : Over.mk t ⟶ A, ∃ x : ∀ i, Over.mk t ⟶ B i, y = ∏ i, x i ≫ φ i) ∧
    (∀ (R : Type) [CommRing R] (T : PAT H (Sp R)) (σ : R →+* ℂ) (D : Datum H) (g : ℕ) (ty : Fin g → (E →+* ℂ))
      (Pe : D.La →+ (Fin g → ℂ)) (e : (Fin g → ℂ) → (Over.mk (spMap σ) ⟶ T.t.G)),
      IsExp T σ D ty Pe e ↔ EllipticFibrePrincipalData.IsExp T.t (spMap σ) D ty Pe e) ∧
    (∀ (D : Datum H) (g : ℕ) (ty : Fin g → (E →+* ℂ)) (p q : ℕ),
      (∀ (Pe : D.La →+ (Fin g → ℂ)) (hP : IsPeriod D ty Pe),
        (∀ Λ : ℝ, ∃ e : {Z : CMLat hP p q // (D.p = p ∧ D.q = q) ∧ ∀ j (τ : E →+* ℂ), √‖τ (Z.hh j : E)‖ ≤ Λ} ≃
            {X : Blocks D p q // EllipticFibrePrincipalData.IsLatData X.1 X.2.1 D X.2.2.1 X.2.2.2.1 X.2.2.2.2.1 X.2.2.2.2.2 Λ ∧
              EllipticFibrePrincipalData.IsPointOf X.2.2.1 X.2.2.2.1 ty Pe}, ∀ Z, (e Z).1 = blocks Z.1) ∧
        ∀ Z : CMLat hP p q, ∃ Λ : ℝ, ∀ j (τ : E →+* ℂ), √‖τ (Z.hh j : E)‖ ≤ Λ) ∧
      (IsTypeFn H D.p D.q ty → ∀ (X : Blocks D p q) (Λ : ℝ),
        EllipticFibrePrincipalData.IsLatData X.1 X.2.1 D X.2.2.1 X.2.2.2.1 X.2.2.2.2.1 X.2.2.2.2.2 Λ ↔
          ∃ (Pe : D.La →+ (Fin g → ℂ)) (hP : IsPeriod D ty Pe) (Z : CMLat hP p q),
            blocks Z = X ∧ (D.p = p ∧ D.q = q) ∧ ∀ j (τ : E →+* ℂ), √‖τ (Z.hh j : E)‖ ≤ Λ)) ∧
    (∀ (K : Type) [Field K] [NumberField K] (δ : ℝ), (∀ x : KeyIn K, IsThetaDeg x δ ↔ EllipticFibrePrincipalData.IsThetaDegOn x δ) ∧
      ∀ P : Out.PolAV (Sp (𝓞 K)),
        (∃ (F : GenFib P) (hg : _) (rig : _) (hr : _) (th : _) (hth : _), IsThetaDeg (F.key hg rig hr th hth) δ) ↔
          EllipticFibrePrincipalData.IsThetaDeg P δ) :=
  ⟨fun χ => ⟨isKroneckerChar_iff χ, logOm_eq⟩, fun _ _ _ _ _ _ => ellMap_iff, fun _ _ _ => isPrincipalAt_iff,
    fun _ _ _ _ C => ⟨hasPeriod_iff C, fun _ _ _ _ h h2 hD => hasPeriod_logOm_iff h h2 hD C⟩,
    fun _ _ _ _ _ _ _ _ _ h => ⟨isKForm_iff h, fun k => ⟨isFam_iff k, isFam_conj_iff k⟩⟩,
    fun _ _ _ _ _ _ _ _ φ hφ _ _ t => Compare.ontoAt_iff φ hφ t, fun _ _ T σ D _ => isExp_iff T σ D,
    fun _ _ _ p q => ⟨fun _ hP => ⟨fun Λ => ⟨latEquiv hP p q Λ, fun _ => rfl⟩, exists_bound⟩,
      fun hty X Λ => isLatData_iff X Λ hty⟩,
    fun _ _ _ δ => ⟨fun x => isThetaDeg_iff x δ, fun P => isThetaDeg_key_iff P δ⟩⟩
end GlobalTheory.CM.FamCompare
