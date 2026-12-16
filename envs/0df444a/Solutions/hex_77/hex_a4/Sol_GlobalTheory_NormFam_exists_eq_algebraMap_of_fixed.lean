-- Prove2me | solution 1 for GlobalTheory.NormFam.exists_eq_algebraMap_of_fixed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T19:51:08.254127+00:00
-- url     : https://prove2.me/submissions/a3d3509d-ed74-4fb6-ba2c-99db34c03cf5

import Definitions.hex_41.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFlagFrame
import Definitions.hex_c8.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHomogeneousInvariantsNorms
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_11.hex_64.Thm_GlobalTheory_Frames_Model_FrameRing_injective
import Theorems.hex_d5.hex_bd.Thm_GlobalTheory_IsCoaction_injective
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.LocM GlobalTheory.TrueGeo GlobalTheory.Cartier GlobalTheory.ProjVar
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.LineNorm MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.NormFam
open MvPolynomial Polynomial
namespace GlobalTheory.NormFam
theorem _root_.solution (A : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [CharZero A] (c : AlgebraicClosure (FractionRing A))
    (hfix : ∀ ρ : AlgebraicClosure (FractionRing A) ≃ₐ[FractionRing A]
      AlgebraicClosure (FractionRing A), ρ c = c)
    (hint : IsIntegral A c) : ∃ a : A, algebraMap A (AlgebraicClosure (FractionRing A)) a = c := by
  have hmem : c ∈ (⊥ : IntermediateField (FractionRing A) (AlgebraicClosure (FractionRing A))) := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup
      (⊥ : IntermediateField (FractionRing A) (AlgebraicClosure (FractionRing A))),
      IntermediateField.mem_fixedField_iff]
    intro ρ _
    exact hfix ρ
  rw [IntermediateField.mem_bot] at hmem
  obtain ⟨k, rfl⟩ := hmem
  have hk : IsIntegral A k :=
    (isIntegral_algebraMap_iff (algebraMap (FractionRing A) (AlgebraicClosure (FractionRing A))).injective).mp hint
  obtain ⟨a, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hk
  exact ⟨a, (IsScalarTower.algebraMap_apply A (FractionRing A) _ a).symm⟩
end GlobalTheory.NormFam
