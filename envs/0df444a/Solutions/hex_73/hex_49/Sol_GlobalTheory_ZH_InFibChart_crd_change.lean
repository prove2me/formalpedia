-- Prove2me | solution 1 for GlobalTheory.ZH.InFibChart.crd_change
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T06:54:46.729656+00:00
-- url     : https://prove2.me/submissions/60d5f5e5-3ad0-4a65-97ae-b3974ad24012

import Mathlib
import Definitions.hex_16.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_BaseFacts
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_f2.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnitCharts
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_97.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HomGenericPoint
import Theorems.hex_ec.hex_76.Thm_GlobalTheory_ZH_InFibChart_hom_genericPoint
import Theorems.hex_79.hex_5a.Thm_GlobalTheory_ZH_InFibChart_crd_change_loc
import Theorems.hex_a7.hex_d8.Thm_GlobalTheory_ZH_CrdCalc_crd_exists
import Theorems.hex_52.hex_34.Thm_GlobalTheory_ZH_CrdCalc_crd_map
import Theorems.hex_fc.hex_19.Thm_GlobalTheory_ZH_CrdCalc_crd_unique
import Theorems.hex_c9.hex_88.Thm_GlobalTheory_ZH_RatModel_val_spMap_comp
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_a9.hex_70.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH Classical
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.InFibChart
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {S : ThetaSys o Ω} {ρ : S.Real} {M : RatModel o Ω}
  {U₀ : M.Z.Opens} {EE : M.Lat S.J} (Q : Clos ρ M U₀ EE)
namespace GlobalTheory.ZH.InFibChart
theorem _root_.solution (hU : (U₀ : Set M.Z).Nonempty) (l l' : Q.Λ) {K : Type} [Field K]
    (x : Sp K ⟶ (Q.P.hom ⁻¹ᵁ Q.W l).toScheme) (x' : Sp K ⟶ (Q.P.hom ⁻¹ᵁ Q.W l').toScheme) (t : Sp K ⟶ M.Z)
    (hx : x' ≫ (Q.P.hom ⁻¹ᵁ Q.W l').ι = x ≫ (Q.P.hom ⁻¹ᵁ Q.W l).ι)
    (ht : x ≫ (Q.P.hom ⁻¹ᵁ Q.W l).ι ≫ Q.P.hom = t)
    {z : M.Z} (hz : t (IsLocalRing.closedPoint K) = z) (hl : z ∈ Q.W l) (hl' : z ∈ Q.W l')
    (g : Matrix S.J S.J (M.O z))
    (hg : (Q.c l).map (valF M.pt (Q.W l)) = (Q.c l').map (valF M.pt (Q.W l')) * g.map (↑))
    {w w' : S.J → K} (hw : Crd (Q.O1.pull (Q.P.hom ⁻¹ᵁ Q.W l).ι) (Q.σ l) x w)
    (hw' : Crd (Q.O1.pull (Q.P.hom ⁻¹ᵁ Q.W l').ι) (Q.σ l') x' w') :
    ∃ u : K, w' = fun j => u * (g.map fun a => M.val t a).mulVec w j := by
  obtain ⟨X, hX⟩ : ∃ X : Sp K ⟶ Q.P.left, X = x ≫ (Q.P.hom ⁻¹ᵁ Q.W l).ι := ⟨_, rfl⟩
  have hXt : X ≫ Q.P.hom = t := by rw [hX, Category.assoc, ht]
  let p : Q.P.left := X (IsLocalRing.closedPoint K)
  have hp : Q.P.hom p = z := by
    rw [← hz, ← hXt]
    exact (Scheme.Hom.comp_apply _ _ _).symm
  let R : Type := Q.P.left.presheaf.stalk p
  let Y : Sp R ⟶ Q.P.left := Q.P.left.fromSpecStalk p
  let φ : R →+* K := (Scheme.stalkClosedPointTo (R := .of K) X).hom
  have hφ : spMap φ ≫ Y = X := Scheme.Spec_stalkClosedPointTo_fromSpecStalk (R := .of K) X
  have hr : Set.range Y = {ξ | ξ ⤳ p} := Scheme.range_fromSpecStalk
  have hlift : ∀ k : Q.Λ, z ∈ Q.W k → ∃ y : Sp R ⟶ (Q.P.hom ⁻¹ᵁ Q.W k).toScheme,
      y ≫ (Q.P.hom ⁻¹ᵁ Q.W k).ι = Y := fun k hk =>
    ⟨IsOpenImmersion.lift _ Y (by
      rw [Scheme.Opens.range_ι, hr]
      exact fun ξ hξ => Specializes.mem_open hξ (Q.P.hom ⁻¹ᵁ Q.W k).isOpen (show Q.P.hom p ∈ Q.W k from hp ▸ hk)),
      IsOpenImmersion.lift_fac _ _ _⟩
  obtain ⟨y, hy⟩ := hlift l hl
  obtain ⟨y', hy'⟩ := hlift l' hl'
  have hxy : spMap φ ≫ y = x := by
    rw [← cancel_mono (Q.P.hom ⁻¹ᵁ Q.W l).ι, Category.assoc, hy, hφ, hX]
  have hxy' : spMap φ ≫ y' = x' := by
    rw [← cancel_mono (Q.P.hom ⁻¹ᵁ Q.W l').ι, Category.assoc, hy', hφ, hX, hx]
  obtain ⟨q, hq⟩ : genericPoint Q.P.left ∈ Set.range Y := hr ▸ genericPoint_specializes p
  have hq' : (Y ≫ Q.P.hom) q = genericPoint M.Z := by
    rw [Scheme.Hom.comp_apply, hq, hom_genericPoint Q hU]
  have hc : (Y ≫ Q.P.hom) (IsLocalRing.closedPoint R) ⤳ z := by
    have : Y (IsLocalRing.closedPoint R) = p := Scheme.fromSpecStalk_closedPoint
    exact specializes_of_eq ((Scheme.Hom.comp_apply _ _ _).trans ((congrArg Q.P.hom this).trans hp))
  obtain ⟨v, hv⟩ := CrdCalc.crd_exists (LB.isLB_pull Q.isLB _) (Q.σ l) y
  obtain ⟨v', hv'⟩ := CrdCalc.crd_exists (LB.isLB_pull Q.isLB _) (Q.σ l') y'
  obtain ⟨u, hu⟩ := crd_change_loc Q l l' y y' (Y ≫ Q.P.hom) (hy'.trans hy.symm)
    (by rw [← Category.assoc, hy]) q hq' hc hl hl' g hg hv hv'
  have k1 := CrdCalc.crd_map φ hv
  have k2 := CrdCalc.crd_map φ hv'
  rw [hxy] at k1
  rw [hxy'] at k2
  obtain ⟨a, ha⟩ := CrdCalc.crd_unique hw k1
  obtain ⟨b, hb⟩ := CrdCalc.crd_unique k2 hw'
  refine ⟨b * φ u * a, funext fun j => ?_⟩
  have hval : ∀ c : M.O z, φ (RatModel.valLoc (Y ≫ Q.P.hom) z hc c) = M.val t c := fun c => by
    rw [← RatModel.val_spMap_comp, ← Category.assoc, hφ, hXt]
  rw [hb j]
  simp only [hu j, map_mul, Matrix.mulVec, dotProduct, map_sum, Matrix.map_apply, hval, ha, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring
end GlobalTheory.ZH.InFibChart
