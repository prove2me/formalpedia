-- Prove2me | solution 1 for GlobalTheory.FieldExtDim.topologicalKrullDim_baseChange_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T20:30:54.570749+00:00
-- url     : https://prove2.me/submissions/974e2dbc-29e5-4d5e-96e7-ac0dcdc70706

import Mathlib
import Definitions.hex_dd.hex_e0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsAlgClosedBaseChange_f3cff642965d7767
import Definitions.hex_07.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SpanFinrankMaximalIdealLeNcardOfLeSupSq
import Definitions.hex_b5.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopologicalKrullDimFieldBaseChangeLe
import Theorems.hex_4f.hex_cc.Thm_GlobalTheory_FieldExtDim_ringKrullDim_tensor_le
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_3a.hex_3a.Thm_GlobalTheory_exists_affine_chart_of_isPullback
import Theorems.hex_36.hex_eb.Thm_GlobalTheory_exists_affine_chart_over
import Theorems.hex_b2.hex_fa.Thm_GlobalTheory_topologicalKrullDim_eq_of_isEmbedding
import Theorems.hex_bc.hex_46.Thm_GlobalTheory_topologicalKrullDim_le_of_forall_exists_isOpen
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e7.hex_d0.Thm_P2M_UpperTheory_Reformulated_B_Qe3b_measurePreserving_swapPi__572dad87e320
import Theorems.hex_44.hex_17.Thm_ReciprocityTheory_AnForm_R_WData_isEmbedding
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.CechPic
open GlobalTheory.ThickeningDetermines (secIdeal)
open scoped TensorProduct
open GlobalTheory GlobalTheory.FieldExtDim
namespace GlobalTheory.FieldExtDim
theorem _root_.solution :
    ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (X X' : Scheme.{0}) (f : X ⟶ Sp k)
      [LocallyOfFiniteType f] (f' : X' ⟶ Sp K) (π : X' ⟶ X),
      IsPullback π f' f (spMap (algebraMap k K)) → topologicalKrullDim X' ≤ topologicalKrullDim X := by
  intro k K _ _ _ X X' f _ f' π H
  refine topologicalKrullDim_le_of_forall_exists_isOpen fun x' => ?_
  obtain ⟨A, _, _, j, _, q, hq, hj⟩ := exists_affine_chart_over f (π x')
  obtain ⟨j₀, _, H₀⟩ := exists_affine_chart_of_isPullback H j hj
  have hft : Algebra.FiniteType k A := by
    have : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap k A))) := by
      rw [← hj]; infer_instance
    exact RingHom.finiteType_algebraMap.mp
      ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp this)
  have hs : Function.Surjective H₀.isoPullback.hom := H₀.isoPullback.hom.homeomorph.surjective
  have hrange : Set.range j₀ = π ⁻¹' Set.range j := by
    rw [← H₀.isoPullback_hom_fst, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
      hs.range_eq, Set.image_univ, Scheme.Pullback.range_fst]
  refine ⟨Set.range j₀, j₀.isOpenEmbedding.isOpen_range, hrange ▸ ⟨q, hq⟩, ?_⟩
  rw [topologicalKrullDim_eq_of_isEmbedding j₀.isOpenEmbedding.isEmbedding rfl]
  calc topologicalKrullDim (Spec (.of (K ⊗[k] A))) = ringKrullDim (K ⊗[k] A) :=
        PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _
    _ ≤ ringKrullDim A := ringKrullDim_tensor_le k K A
    _ = topologicalKrullDim (Set.range j) :=
        ((topologicalKrullDim_eq_of_isEmbedding j.isOpenEmbedding.isEmbedding rfl).trans
          (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim A)).symm
    _ ≤ topologicalKrullDim X := topologicalKrullDim_subspace_le _ _
end GlobalTheory.FieldExtDim
