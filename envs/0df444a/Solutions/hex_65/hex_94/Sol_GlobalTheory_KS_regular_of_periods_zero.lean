-- Prove2me | solution 1 for GlobalTheory.KS.regular_of_periods_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T21:58:16.091625+00:00
-- url     : https://prove2.me/submissions/b9241641-bf55-4c71-b0fb-afb20a16dc1a

import Mathlib
import Definitions.hex_89.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsSymm
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_48.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniqueUniformisingVectorVerticalTangentStatement
import Definitions.hex_51.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFibreCoords
import Definitions.hex_a1.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsDifferentiableOnVerticalVectorFieldStatement
import Definitions.hex_11.hex_19.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLocalDerivationAlongFibreOfSmooth
import Definitions.hex_65.hex_82.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_InvariantVectorFieldAbelianVarietyAlgebraic
import Definitions.hex_76.hex_17.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LocDerRegularCoeff
import Definitions.hex_95.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_AlgebraicCoboundaryOfHolomorphicCoboundary
import Definitions.hex_ca.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HolomorphicLiftRegularOfPeriodsZero
import Theorems.hex_dd.hex_3d.Thm_GlobalTheory_KS_ZeroClass_locDer_sub
import Theorems.hex_6c.hex_9e.Thm_GlobalTheory_KS_ZeroClass_vector_ext
import Theorems.hex_e7.hex_c9.Thm_GlobalTheory_KS_ZeroClass_exists_periodic_vector
import Theorems.hex_0e.hex_55.Thm_GlobalTheory_KS_algebraic_coboundary_of_holomorphic_coboundary
import Theorems.hex_35.hex_e8.Thm_GlobalTheory_KS_exists_locDer_of_smooth
import Theorems.hex_72.hex_ac.Thm_GlobalTheory_KS_invariant_field_algebraic
import Theorems.hex_98.hex_56.Thm_GlobalTheory_KS_locDer_regular_coeff
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply


section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct ContDiff
open GlobalTheory.KS
noncomputable section
namespace GlobalTheory.KS.ZeroClass
open VertReg
section
variable {R : Type} [CommRing R] {Y X : Scheme.{0}} {q : Y ⟶ Sp ℂ} {p : X ⟶ Sp R} {m : Y ⟶ X} {D : R → ℂ}
end
variable {P₀ : Out.PolAV (Sp ℂ)} {u : HolUnif P₀.A P₀.L P₀.g} {Hm : Matrix (Fin P₀.g) (Fin P₀.g) ℂ} {χ : u.Λ → ℂ}
  {R : Type} [CommRing R] {x₀ : R →+* ℂ} {X : Scheme.{0}} {p : X ⟶ Sp R} {m : P₀.A.left ⟶ X}
private theorem valAt'_sub' {X : Scheme.{0}} (x : Sp ℂ ⟶ X) (U : X.Opens) (hx : ⊤ ≤ x ⁻¹ᵁ U)
    (a b : Γ(X, U)) : valAt' x U (a - b) = valAt' x U a - valAt' x U b := by
  simp only [valAt', dif_pos hx, valAt, map_sub]
private theorem valAt'_add_of_top_le {X : Scheme.{0}} (x : Sp ℂ ⟶ X) (U : X.Opens) (hx : ⊤ ≤ x ⁻¹ᵁ U)
    (a b : Γ(X, U)) : valAt' x U (a + b) = valAt' x U a + valAt' x U b := by
  simp only [valAt', dif_pos hx, valAt, map_add]
private theorem valAt'_mul_of_top_le {X : Scheme.{0}} (x : Sp ℂ ⟶ X) (U : X.Opens) (hx : ⊤ ≤ x ⁻¹ᵁ U)
    (a b : Γ(X, U)) : valAt' x U (a * b) = valAt' x U a * valAt' x U b := by
  simp only [valAt', dif_pos hx, valAt, map_mul]
private theorem valAt'_finset_sum {X : Scheme.{0}} (x : Sp ℂ ⟶ X) (U : X.Opens) (hx : ⊤ ≤ x ⁻¹ᵁ U)
    {κ : Type} (s : Finset κ) (F : κ → Γ(X, U)) : valAt' x U (∑ i ∈ s, F i) = ∑ i ∈ s, valAt' x U (F i) := by
  simp only [valAt', dif_pos hx, valAt, map_sum]
private theorem valAt'_comp' {Y X : Scheme.{0}} (y : Sp ℂ ⟶ Y) (m : Y ⟶ X) (W : X.Opens) (f : Γ(X, W)) :
    valAt' (y ≫ m) W f = valAt' y (m ⁻¹ᵁ W) ((m.app W).hom f) := by
  by_cases hy : ⊤ ≤ (y ≫ m) ⁻¹ᵁ W
  · have hy' : ⊤ ≤ y ⁻¹ᵁ (m ⁻¹ᵁ W) := hy
    rw [valAt', dif_pos hy, valAt', dif_pos hy', valAt, valAt]
    first
      | (rw [Scheme.comp_appLE]; rfl)
      | simp [Scheme.comp_appLE]
      | simp [Scheme.Hom.comp_appLE]
  · have hy' : ¬ ⊤ ≤ y ⁻¹ᵁ (m ⁻¹ᵁ W) := hy
    rw [valAt', dif_neg hy, valAt', dif_neg hy']
private theorem valAt'_resG_of_top_le {X : Scheme.{0}} (x : Sp ℂ ⟶ X) {U V : X.Opens} (h : V ≤ U) (hx : ⊤ ≤ x ⁻¹ᵁ V)
    (a : Γ(X, U)) : valAt' x V (resG X h a) = valAt' x U a := by
  have hx' : ⊤ ≤ x ⁻¹ᵁ U := fun p hp => h (hx hp)
  rw [valAt', dif_pos hx, valAt', dif_pos hx', valAt, valAt, resG]
  congr 1
  exact congrArg (fun φ => φ.hom a) (x.map_appLE hx (homOfLE h).op)
private theorem continuousLinearMap_apply_eq_sum_single {n : ℕ} (φ : (Fin n → ℂ) →L[ℂ] ℂ) (w : Fin n → ℂ) :
    φ w = ∑ b, w b * φ (Pi.single b 1) := by
  conv_lhs => rw [← Finset.univ_sum_single w]
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [show Pi.single a (w a) = w a • (Pi.single a 1 : Fin n → ℂ) by
    ext j; by_cases hj : j = a <;> simp [hj], map_smul, smul_eq_mul]
end GlobalTheory.KS.ZeroClass
namespace GlobalTheory.KS
open ZeroClass
end GlobalTheory.KS
end
end

set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct ContDiff
open GlobalTheory.KS
noncomputable section
open GlobalTheory GlobalTheory.KS
open ZeroClass
namespace GlobalTheory.KS
theorem _root_.solution : Out.Laws → ∀ (P₀ : Out.PolAV (Sp ℂ)) (u : HolUnif P₀.A P₀.L P₀.g) (Hm : Matrix (Fin P₀.g) (Fin P₀.g) ℂ) (χ : u.Λ → ℂ), GoodU u Hm χ → ∀ (R : Type) [CommRing R] (x₀ : R →+* ℂ) (X : Scheme.{0}) (p : X ⟶ Sp R) (m : P₀.A.left ⟶ X), Smooth p → IsPullback m P₀.A.hom p (spMap x₀) → ∀ D s, IsDer x₀ D → KSRel u p m D 0 s → ∀ W₀, IsAffineOpen W₀ → ∀ W, W ≤ W₀ → ∀ f : Γ(X, W), ∃ a : Γ(P₀.A.left, m ⁻¹ᵁ W), ∀ z ∈ dom u m W, valAt' (u.ex z).left (m ⁻¹ᵁ W) a = s z W f := by
  intro hL P₀ u Hm χ hu R _ x₀ X p m hp hm D s hD hs W₀ hW₀ W hWW₀ f
  choose dd hdd using fun i : X.affineOpens =>
    exists_locDer_of_smooth R x₀ P₀.A.left X P₀.A.hom p m D i.1 hp hm.w hD i.2
  choose ww hww hper hrep using fun i : X.affineOpens => exists_periodic_vector hu hp hm hs (hdd i)
  choose cc hcc using fun i j : X.affineOpens =>
    locDer_regular_coeff P₀ u Hm χ hu R x₀ X p m hp hm _ _ (locDer_sub (hdd i) (hdd j))
  have hrel : ∀ (i j : X.affineOpens) z, z ∈ dom u m (i.1 ⊓ j.1) →
      ww j z - ww i z = fun a => valAt' (u.ex z).left (m ⁻¹ᵁ (i.1 ⊓ j.1)) (cc i j a) := by
    intro i j z hz
    refine vector_ext hu hp hm hz fun W' hW' hzW' f' => ?_
    have e1 := hrep i W' (hW'.trans inf_le_left) f' z hzW'
    have e2 := hrep j W' (hW'.trans inf_le_right) f' z hzW'
    have e3 := hcc i j W' hW' f' z hzW'
    rw [valAt'_sub' (u.ex z).left (m ⁻¹ᵁ W') hzW'] at e3
    rw [map_sub, ← e3]
    linear_combination e1 - e2
  have hcov : ⨆ i : X.affineOpens, m ⁻¹ᵁ i.1 = ⊤ := by
    refine eq_top_iff.mpr fun y _ => ?_
    have hy : m.base y ∈ (⨆ i : X.affineOpens, (i.1 : X.Opens)) := by
      rw [iSup_affineOpens_eq_top X]; trivial
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hy
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i, hi⟩
  let i₀ : X.affineOpens := ⟨W₀, hW₀⟩
  have hcob : ∀ a : Fin P₀.g, ∃ e : Γ(P₀.A.left, m ⁻¹ᵁ W₀), ∀ z, ⊤ ≤ (u.ex z).left ⁻¹ᵁ (m ⁻¹ᵁ W₀) →
      valAt' (u.ex z).left (m ⁻¹ᵁ W₀) e = ww i₀ z a := fun a =>
    algebraic_coboundary_of_holomorphic_coboundary hL P₀ u Hm χ hu X.affineOpens (fun i => m ⁻¹ᵁ i.1)
      (fun i j => cc i j a) (fun i z => ww i z a) hcov
      (fun i => ⟨(differentiableOn_pi.mp (hww i)) a, fun l z hz => congrFun (hper i l z hz) a⟩)
      (fun i j z hz => (congrFun (hrel i j z hz) a).symm) i₀
  choose ee hee using hcob
  choose δ hδ hδv using fun b : Fin P₀.g => invariant_field_algebraic P₀ u Hm χ hu (Pi.single b 1)
  have hW' : m ⁻¹ᵁ W ≤ m ⁻¹ᵁ W₀ := fun y hy => hWW₀ hy
  refine ⟨dd i₀ W f + ∑ b, resG P₀.A.left hW' (ee b) *
    (show Γ(P₀.A.left, m ⁻¹ᵁ W) from δ b (m ⁻¹ᵁ W) ((m.app W).hom f)), fun z hz => ?_⟩
  have hz0 : ⊤ ≤ (u.ex z).left ⁻¹ᵁ (m ⁻¹ᵁ W₀) := fun y hy => hWW₀ (hz hy)
  have hzW : ⊤ ≤ (u.ex z).left ⁻¹ᵁ (m ⁻¹ᵁ W) := hz
  rw [hrep i₀ W hWW₀ f z hz, valAt'_add_of_top_le _ _ hzW, valAt'_finset_sum _ _ hzW]
  congr 1
  rw [continuousLinearMap_apply_eq_sum_single (fderiv ℂ (fn u m W f) z) (ww i₀ z)]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hv : valAt' (u.ex z).left (m ⁻¹ᵁ W) (show Γ(P₀.A.left, m ⁻¹ᵁ W) from δ b (m ⁻¹ᵁ W) ((m.app W).hom f)) =
      fderiv ℂ (fun z' => valAt' (u.ex z').left (m ⁻¹ᵁ W) ((m.app W).hom f)) z (Pi.single b 1) :=
    hδv b (m ⁻¹ᵁ W) ((m.app W).hom f) z hzW
  have efn : (fun z' => valAt' (u.ex z').left (m ⁻¹ᵁ W) ((m.app W).hom f)) = fn u m W f :=
    funext fun z' => (valAt'_comp' _ _ _ _).symm
  rw [valAt'_mul_of_top_le _ _ hzW, valAt'_resG_of_top_le _ hW' hzW, hee b z hz0, hv, efn]
end GlobalTheory.KS
