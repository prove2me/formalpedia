-- Prove2me | solution 1 for GlobalTheory.CompFun.mem_connectedComponent_of_fst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T02:35:56.602743+00:00
-- url     : https://prove2.me/submissions/d1987b30-2d2f-4761-8ca9-4a18f95d353e

import Mathlib
import Definitions.hex_54.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_PermutesRefl
import Definitions.hex_da.hex_a3.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnFree
import Definitions.hex_7a.hex_12.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIdempotentSectionFamily
import Definitions.hex_99.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_MemRangeOfIsAlgebraicRatFun
import Definitions.hex_b2.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsWeightZeroSectionOfPeriodSpaceFunction
import Theorems.hex_33.hex_81.Thm_GlobalTheory_CompFun_eq_of_fst_eq
import Theorems.hex_32.hex_43.Thm_GlobalTheory_GeomIrr_flat_of_field
import Theorems.hex_e4.hex_f0.Thm_GlobalTheory_KeyFam_isPreirreducible_connectedComponent_of_smooth
import Theorems.hex_3a.hex_ad.Thm_GlobalTheory_TorusUnit_IsCharNear_residueField
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_6d.hex_36.Thm_P2M_ReciprocityTheory_L2DbarEstimates_Y_grow__0127ce8a0150
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.PureType GlobalTheory.CompRat
open scoped CategoryTheory.Obj TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CompFun
open GlobalTheory.CompIdem
namespace GlobalTheory.CompFun
theorem _root_.solution {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    [FiniteDimensional K F] {Y : Scheme.{0}} (s : Y ⟶ Sp K) [Smooth s]
    (h : ∀ (Z : irreducibleComponents Y) (x : Y.residueField (Z.2.1 : IsIrreducible Z.1).genericPoint),
      (Spec.preimage (Y.fromSpecResidueField _ ≫ s)).hom.IsIntegralElem x →
      x ∈ (Spec.preimage (Y.fromSpecResidueField _ ≫ s)).hom.range)
    (a b : ↥(pullback s (spMap (algebraMap K F))))
    (hab : pullback.fst s (spMap (algebraMap K F)) a ∈
      connectedComponent (pullback.fst s (spMap (algebraMap K F)) b)) :
    a ∈ connectedComponent b := by
  let π := pullback.fst s (spMap (algebraMap K F))
  haveI : Flat (spMap (algebraMap K F)) :=
    (HasRingHomProperty.Spec_iff (P := @Flat)).2 (GlobalTheory.GeomIrr.flat_of_field _)
  obtain ⟨Z, hZ, hle⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible (connectedComponent (π b))
    ⟨⟨_, mem_connectedComponent⟩, GlobalTheory.KeyFam.isPreirreducible_connectedComponent_of_smooth s _⟩
  have hg := (hZ.1 : IsIrreducible Z).isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents Z hZ)
  obtain ⟨a', ha, ea⟩ := Flat.generalizingMap π (hg.specializes (hle hab))
  obtain ⟨b', hb, eb⟩ := Flat.generalizingMap π (hg.specializes (hle mem_connectedComponent))
  obtain rfl : a' = b' := eq_of_fst_eq s _ (h ⟨Z, hZ⟩) a' b' ea eb
  have h1 := ha.mem_closed isClosed_connectedComponent mem_connectedComponent
  have h2 := hb.mem_closed isClosed_connectedComponent mem_connectedComponent
  rwa [connectedComponent_eq h2] at h1
end GlobalTheory.CompFun
