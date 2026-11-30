-- Prove2me | solution 1 for GlobalTheory.InvFieldBasis.existsUnique_coeff_affine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T16:17:25.543768+00:00
-- url     : https://prove2.me/submissions/25d8c6ac-3e3f-485b-baf4-dad6adf141ae

import Mathlib
import Definitions.hex_53.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsInvDer
import Definitions.hex_0c.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LeISupInfPreimage
import Definitions.hex_58.hex_28.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ConstThickeningFieldStructure
import Definitions.hex_a9.hex_19.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniqueInvariantVectorFieldOfTangent
import Definitions.hex_8b.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PreimageTranslate
import Definitions.hex_6e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TangentBijectionOfValues
import Definitions.hex_4b.hex_87.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsLieBasisBaseChange
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_34.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_InvariantVectorFieldsBasisVerticalDerivations
import Theorems.hex_ee.hex_27.Thm_GlobalTheory_InvFieldBasis_existsUnique_coeff_alg
import Theorems.hex_16.hex_56.Thm_GlobalTheory_InvFieldBasis_evalPt_pbT
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_90.hex_c6.Thm_GlobalTheory_TangentOrigin_eq_spMap_of_evalPt
import Theorems.hex_85.hex_4c.Thm_GlobalTheory_TangentOrigin_eq_spec_fromSpec
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct ContDiff
open GlobalTheory.KS GlobalTheory.TangentOrigin GlobalTheory.SqZero GlobalTheory.LieBaseChange
open ReciprocityTheory.ChartRestriction.G.Chart (sp fstD pushR pullR fB)
open TrivSqZeroExt (inl inr)
noncomputable section
open GlobalTheory GlobalTheory.InvFieldBasis
variable {K : Type} [Field K] {G : Over (Sp K)} [GrpObj G] {n : ℕ}
variable {C : Type} [CommRing C] [Algebra K C] {B : Type} [CommRing B] [Algebra K B]
namespace GlobalTheory.InvFieldBasis
theorem _root_.solution [Smooth G.hom] {v : Fin n → (epsR K ⟶ G)} (hv : IsLieBasis v)
    {dd : Fin n → ∀ O : G.left.Opens, Γ(G.left, O) → Γ(G.left, O)} (hd : ∀ i, IsInvDer (v i) (dd i))
    {R : Type} [CommRing R] (x₀ : R →+* K) {X : Scheme.{0}} (p : X ⟶ Sp R) (m : G.left ⟶ X)
    (H : IsPullback m G.hom p (spMap x₀)) {T : Scheme.{0}} (y : T ⟶ G.left) {W : X.Opens} (hW : IsAffineOpen W)
    {V : T.Opens} (hV : IsAffineOpen V) (h : V ≤ y ⁻¹ᵁ (m ⁻¹ᵁ W)) (δ : Γ(X, W) → Γ(T, V))
    (hadd : ∀ f f', δ (f + f') = δ f + δ f')
    (hmul : ∀ f f', δ (f * f') = pbT y ((m.app W).hom f) V * δ f' + pbT y ((m.app W).hom f') V * δ f)
    (hbase : ∀ r, δ (constFn p W r) = 0) :
    ∃! c : Fin n → Γ(T, V), ∀ f, δ f = ∑ a, c a * pbT y (dd a _ ((m.app W).hom f)) V := by
  classical
  have hfs : ⊤ ≤ hV.fromSpec ⁻¹ᵁ V := hV.fromSpec_preimage_self.ge
  have L0 : ∀ s, evalPt (R := Γ(T, V)) hV.fromSpec V hfs s = s := by
    have e := eq_spec_fromSpec hV hV.fromSpec hfs
    have e2 : Spec.map (CommRingCat.ofHom (evalPt (R := Γ(T, V)) hV.fromSpec V hfs)) = 𝟙 _ := by
      rw [← cancel_mono hV.fromSpec, Category.id_comp]
      exact e.symm
    have e3 : CommRingCat.ofHom (evalPt (R := Γ(T, V)) hV.fromSpec V hfs) = 𝟙 _ :=
      Spec.map_inj.mp (by rw [e2, Spec.map_id])
    intro s
    have e4 := congrArg (fun q => q.hom s) e3
    simpa using e4
  let φ : K →+* Γ(T, V) := (evalPt (R := Γ(T, V)) (hV.fromSpec ≫ y ≫ G.hom) ⊤ le_rfl).comp
    (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom
  letI : Algebra K Γ(T, V) := φ.toAlgebra
  have hφ : (hV.fromSpec ≫ y) ≫ G.hom = (sp (R₀ := K) Γ(T, V)).hom := by
    rw [Category.assoc]
    exact eq_spMap_of_evalPt _ φ (fun _ => rfl)
  let y' : sp (R₀ := K) Γ(T, V) ⟶ G := Over.homMk (hV.fromSpec ≫ y) hφ
  have hkey : ∀ (g : Γ(G.left, m ⁻¹ᵁ W)) (h' : ⊤ ≤ y'.left ⁻¹ᵁ (m ⁻¹ᵁ W)),
      evalPt y'.left (m ⁻¹ᵁ W) h' g = pbT y g V := by
    intro g h'
    rw [← L0 (pbT y g V)]
    exact (evalPt_pbT hV.fromSpec y h hfs y'.left rfl h' g).symm
  have hy' : ⊤ ≤ y'.left ⁻¹ᵁ (m ⁻¹ᵁ W) := le_trans hfs (fun x hx => h hx)
  obtain ⟨c, hc, hu⟩ := existsUnique_coeff_alg (C := Γ(T, V)) hv hd x₀ p m H y' hW hy' δ hadd
    (by intro f f'; rw [hmul, hkey, hkey]) hbase
  refine ⟨c, fun f => (hc f).trans (by simp only [hkey]), fun c' hc' => hu c' fun f => (hc' f).trans ?_⟩
  simp only [hkey]
end GlobalTheory.InvFieldBasis
