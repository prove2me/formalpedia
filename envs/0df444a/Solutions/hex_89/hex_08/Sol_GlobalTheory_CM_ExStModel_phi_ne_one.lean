-- Prove2me | solution 1 for GlobalTheory.CM.ExStModel.phi_ne_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:50:09.710149+00:00
-- url     : https://prove2.me/submissions/3deaf9cd-26a4-4d01-8884-e0ff67a5763c

import Mathlib
import Definitions.hex_64.hex_0b.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_ExistsPrincipalLattice
import Definitions.hex_fb.hex_8d.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_PhiNeOne
import Theorems.hex_40.hex_bd.Thm_GlobalTheory_CM_ExStModel_unit_comp
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_b3.hex_13.Thm_GlobalTheory_PrincipalDatum_act_tmul
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_f3.hex_80.Thm_GlobalTheory_coe_symplecticGroupMap
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.PrincipalDatum.act_tmul
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.coe_symplecticGroupMap
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CM GlobalTheory.CM.ExStModel
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
namespace GlobalTheory.CM.ExStModel
theorem _root_.solution (hS : CMExistsSt) (D : Datum H) (l : Level H) (Xo : Moduli D l)
    (g : ℕ) (ty : Fin g → (E →+* ℂ)) (FU : FamilyUnif Xo (algebraMap (KA l) ℂ) ty) (i : Fin FU.n)
    (Pe : (FU.Di i).La →+ (Fin g → ℂ)) (hP : IsPeriod (FU.Di i) ty Pe) (Z : CMLat hP D.p D.q) :
    ∃ (K₁ : IntermediateField ℚ ℂ) (_ : NumberField K₁) (ρ : 𝓞 K₁) (X : CMObj H K₁ ρ (algebraMap K₁ ℂ) D.p D.q),
      X.hh = Z.hh ∧ ∀ j, Z.f j ≠ 0 → X.φ j ≠ 1 := by
  obtain ⟨K₁, hK, hk, ρ, X, y, t₀, m, m', gA, tyA, PA, e, F, -, -, hh, -, hy, -, hF, hx⟩ :=
    hS E H D l Xo g ty FU i Pe hP Z ⊥ inferInstance
  refine ⟨K₁, hK, ρ, X, hh, fun j hj h1 => hj ?_⟩
  have hmem : ∀ z, F j z ∈ Pe.range := fun z => by
    rw [← FU.ex_ker i Pe hP]
    have hc : spMap (algebraMap K₁ ℂ) ≫ spMap (algebraMap (𝓞 K₁) K₁) =
        spMap ((algebraMap K₁ ℂ).comp (algebraMap (𝓞 K₁) K₁)) := by
      show Spec.map _ ≫ Spec.map _ = Spec.map _
      rw [← Spec.map_comp]; rfl
    have := hx j z (1 : Over.mk (spMap (algebraMap K₁ ℂ)) ⟶ t₀.G).left (Over.w _) (by
      rw [unit_comp m' _ _ hc, h1]; simp)
    rw [unit_comp m _ _ hy] at this
    exact Over.OverMorphism.ext this.symm
  have hz : ∀ z, F j z = 0 := fun z => by
    haveI := hP.2.2.1
    have hcont : Continuous fun c : ℂ => (⟨F j (c • z), hmem _⟩ : Pe.range) := by
      refine Continuous.subtype_mk ?_ _
      simp only [map_smul]
      fun_prop
    have := PreconnectedSpace.constant inferInstance hcont (x := 1) (y := 0)
    simpa using this
  ext a
  apply hP.2.1
  rw [← hF, hz]; simp
end GlobalTheory.CM.ExStModel
