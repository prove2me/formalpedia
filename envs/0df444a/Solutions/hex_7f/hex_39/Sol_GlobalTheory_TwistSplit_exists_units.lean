-- Prove2me | solution 1 for GlobalTheory.TwistSplit.exists_units
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T08:21:30.390149+00:00
-- url     : https://prove2.me/submissions/dfa582c8-38b3-4a54-b23d-f3efe52dd1fd

import Mathlib
import Definitions.hex_b9.hex_40.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_SectionsHaveFiniteDimension
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_45.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SectionsHaveFiniteDimensionInvarianceIsomorphism
import Definitions.hex_f9.hex_91.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqBasicOpen
import Definitions.hex_9f.hex_43.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_NonemptyEquivPiOfWeights
import Definitions.hex_1a.hex_00.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsGenTranslEqPairing
import Definitions.hex_5a.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsIffCommIsOfAndLiftSubsingleton
import Definitions.hex_d5.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueDescendOfTorsionInvariant
import Definitions.hex_d7.hex_95.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FinrankSectionsPullbackMulByNTwists
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZV
noncomputable section
open GlobalTheory GlobalTheory.TwistSplit
open GlobalTheory.MulSplit GlobalTheory.SecDim
variable {K : Type} [Field K] {Y : Scheme.{0}} {M N : LB Y} {q : Y ⟶ Y} {G : Type} {τ : G → (Y ⟶ Y)}
namespace GlobalTheory.TwistSplit
theorem _root_.solution {X : Scheme.{0}} {L : LB X} (hL : L.IsLB) {I : Type} [Fintype I] (φ : I → (Y ⟶ X)) (ε : I → ℤ)
    (hτq : ∀ g, τ g ≫ q = q) (w : (LB.LinComb L (fun k => q ≫ φ k) ε).Gen) (hw : w.IsGen)
    (c : G → ∀ y : Y, Y.presheaf.stalk y)
    (hc : ∀ g (y : Y) J, Good L y J → (val w (τ g) y J).val = c g y * (val w (𝟙 Y) y J).val) :
    ∃ u : ∀ l, Γ(Y, q ⁻¹ᵁ (LB.LinComb L φ ε).U l)ˣ,
      (∀ (y : Y) l l', q y ∈ (LB.LinComb L φ ε).U l → q y ∈ (LB.LinComb L φ ε).U l' →
        gm (𝟙 Y) y (q ⁻¹ᵁ (LB.LinComb L φ ε).U l) (u l) =
          gm (𝟙 Y ≫ q) y ((LB.LinComb L φ ε).U l ⊓ (LB.LinComb L φ ε).U l') ((LB.LinComb L φ ε).g l l') *
            gm (𝟙 Y) y (q ⁻¹ᵁ (LB.LinComb L φ ε).U l') (u l')) ∧
      ∀ g (y : Y) l, q y ∈ (LB.LinComb L φ ε).U l →
        (gm (𝟙 Y ≫ τ g) y (q ⁻¹ᵁ (LB.LinComb L φ ε).U l) (u l)).val =
          c g y * (gm (𝟙 Y) y (q ⁻¹ᵁ (LB.LinComb L φ ε).U l) (u l)).val := by
  have le : ∀ j, q ⁻¹ᵁ LB.wchart L φ j ≤ LB.wchart L (fun k => q ≫ φ k) j :=
    fun j _ hy => Set.mem_iInter.2 fun k => Set.mem_iInter.1 hy k
  refine ⟨fun l => res (le l) (w.s l), fun y l l' hl hl' => ?_, fun g y l hl => ?_⟩
  · refine (gm_res (𝟙 Y) y (le l) hl _).trans ((gen_trans hw (𝟙 Y) y (le l hl) (le l' hl')).trans
      (congrArg₂ (· * ·) (Eq.trans ?_ (gm_linComb L φ ε (𝟙 Y ≫ q) y l l' hl hl').symm)
        (gm_res (𝟙 Y) y (le l') hl' _).symm))
    simp only [trF, Category.assoc]
  · have hl' : τ g y ∈ q ⁻¹ᵁ LB.wchart L φ l := (congrArg (fun t => t y ∈ LB.wchart L φ l) (hτq g)).mpr hl
    choose J hJ using fun χ : Y ⟶ X => exists_chart hL (χ y)
    have e₁ := (gm_res (τ g) y (le l) hl' _).trans (gen_trans hw (τ g) y (le l hl') (Good.mem hJ _ _))
    have e₂ := (gm_res (𝟙 Y) y (le l) hl _).trans (gen_trans hw (𝟙 Y) y (le l hl) (Good.mem hJ _ _))
    have e₃ : trF (fun k => q ≫ φ k) ε (τ g) y l (fun k => J (τ g ≫ q ≫ φ k)) =
        trF (fun k => q ≫ φ k) ε (𝟙 Y) y l (fun k => J (𝟙 Y ≫ q ≫ φ k)) := by
      have e : ∀ k, τ g ≫ q ≫ φ k = 𝟙 Y ≫ q ≫ φ k := fun k => by
        rw [← Category.assoc, hτq, Category.id_comp]
      refine Finset.prod_congr rfl fun k _ => ?_
      show gm (τ g ≫ q ≫ φ k) y (L.U (l k) ⊓ L.U (J (τ g ≫ q ≫ φ k))) (L.g (l k) (J (τ g ≫ q ≫ φ k))) ^ _ =
        gm (𝟙 Y ≫ q ≫ φ k) y (L.U (l k) ⊓ L.U (J (𝟙 Y ≫ q ≫ φ k))) (L.g (l k) (J (𝟙 Y ≫ q ≫ φ k))) ^ _
      rw [e]
    rw [Category.id_comp]
    refine (congrArg Units.val e₁).trans (Eq.trans ?_ (congrArg (fun t : (Y.presheaf.stalk y)ˣ => c g y * t.val) e₂).symm)
    rw [Units.val_mul, Units.val_mul, e₃, mul_left_comm]
    exact congrArg _ (hc g y J hJ)
end GlobalTheory.TwistSplit
