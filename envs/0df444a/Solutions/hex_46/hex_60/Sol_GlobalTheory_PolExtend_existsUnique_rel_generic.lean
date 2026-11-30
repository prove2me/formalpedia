-- Prove2me | solution 1 for GlobalTheory.PolExtend.existsUnique_rel_generic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T16:06:00.710169+00:00
-- url     : https://prove2.me/submissions/798d2804-4786-4c69-8683-fc6f18a5ecfb

import Mathlib
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_aa.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIsoOfSectionRingEquiv
import Definitions.hex_2c.hex_47.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIsoOfCompatibleAbelianThickenings
import Definitions.hex_d6.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsAffineOpenNonzeroLocusOfUniversallyClosed
import Definitions.hex_19.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLineBundleGeneratorExtendingDensePart
import Definitions.hex_dd.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FiniteResidueFieldIntegralClosurePadicInt
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeAndExtendOfGenericHoms
import Definitions.hex_c9.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PolAVIsoExtendsOfIsIntegrallyClosed
import Theorems.hex_c9.hex_1c.Thm_GlobalTheory_PolExtend_existsUnique_rel_dense
import Theorems.hex_6a.hex_a9.Thm_GlobalTheory_PolExtend_eSec_fst
import Theorems.hex_45.hex_03.Thm_GlobalTheory_PolExtend_exists_hom_dvr
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_d9.hex_c1.Thm_GlobalTheory_ExtUnique_spec_fractionRing
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_a1.hex_25.Thm_GlobalTheory_geometricallyIntegral_of_isAbelianScheme
import Theorems.hex_b0.hex_27.Thm_GlobalTheory_isSemiAbelian_of_isAbelianScheme
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GlobalTheory GlobalTheory.PolExtend
open GlobalTheory.Algebraise GlobalTheory.SectionRingIso GlobalTheory.GenericExtend TopologicalSpace
namespace GlobalTheory.PolExtend
theorem _root_.solution
    (hext : ∀ (T K : Type) [CommRing T] [IsDomain T] [IsDiscreteValuationRing T] [Field K]
      [Algebra T K] [IsFractionRing T K] (G G' : Over (Sp T)) [GrpObj G] [GrpObj G'],
      IsSemiAbelian G → IsSemiAbelian G' →
      ∀ f : (Over.pullback (spMap (algebraMap T K))).obj G ⟶
        (Over.pullback (spMap (algebraMap T K))).obj G', IsMonHom f →
        ∃! F : G ⟶ G', IsMonHom F ∧ (Over.pullback (spMap (algebraMap T K))).map F = f)
    {R : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R] (P P' : PolAV (Sp R))
    (φ : (Over.pullback (jK R)).obj P'.A ⟶ (Over.pullback (jK R)).obj P.A) [IsMonHom φ]
    {g : pullback P'.A.hom (jK R) ⟶ P.A.left} (hg : g = φ.left ≫ pullback.fst P.A.hom (jK R))
    (v : LB.Iso (P'.L.pull (pullback.fst P'.A.hom (jK R))) (P.L.pull g)) (hv : v.IsGen) {j₀ : P.L.ι} {j₀' : P'.L.ι}
    (h₀ : ∀ s, eSec P.A s ∈ P.L.U j₀) (h₀' : ∀ s, eSec P'.A s ∈ P'.L.U j₀')
    (hn : ∀ (T : Scheme.{0}) (κ : T ⟶ Sp (FractionRing R)) (z : T),
      gw v (κ ≫ eSec ((Over.pullback (jK R)).obj P'.A)) z j₀ (fun _ => j₀') = 1) (n : ℕ) (b : H0 P.L n) :
    ∃! a : H0 P'.L n, Rel (T := fun _ => pullback P'.A.hom (jK R)) (fun _ => g)
      (fun _ => pullback.fst P'.A.hom (jK R)) (fun _ => v) a b := by
  subst hg
  obtain ⟨_, _⟩ := ExtUnique.spec_fractionRing R (FractionRing R)
  have : IsPreimmersion (jK R) := IsPreimmersion.of_isLocalization (nonZeroDivisors R)
  have : Flat (jK R) := by
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    exact RingHom.flat_algebraMap_iff.2 (IsLocalization.flat _ (nonZeroDivisors R))
  have := P'.isAb.smooth
  have := geometricallyIntegral_of_isAbelianScheme P'.A (h := P'.isAb)
  exact existsUnique_rel_dense (jK R) P'.A.hom (e := eSec P'.A) (Over.w η[P'.A]) P.isLB P'.isLB v hv
    (e₀ := eSec P.A) (eSec_fst (jK R) P'.A) h₀ h₀' hn
    (exists_hom_dvr hext (jK R) (isSemiAbelian_of_isAbelianScheme _ P'.isAb)
      (isSemiAbelian_of_isAbelianScheme _ P.isAb) φ) b
end GlobalTheory.PolExtend
