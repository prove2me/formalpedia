-- Prove2me | solution 1 for GlobalTheory.ProperCut.ringKrullDim_stalk_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T18:46:32.960335+00:00
-- url     : https://prove2.me/submissions/bce54117-7f21-4498-a8ad-e572c17fb806

import Mathlib
import Definitions.hex_2e.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopologicalKrullDimLeZeroOfSubset
import Definitions.hex_ce.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsQuasiRegularSeqOfIsFreeGen
import Definitions.hex_82.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RingKrullDimQuotientEqOfMemMinimalPrimes
import Definitions.hex_92.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResidueDegreeOfIsOpenImmersion
import Definitions.hex_3a.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TopSelfEqLengthOfSmooth_5266c0695389b5e2
import Theorems.hex_82.hex_94.Thm_GlobalTheory_Adelic_mem_support_cutIdeal
import Theorems.hex_98.hex_65.Thm_GlobalTheory_VB_IsSplitBy_injective
import Theorems.hex_61.hex_ee.Thm_GlobalTheory_exists_affine_chart_trdeg_eq
import Theorems.hex_b2.hex_fa.Thm_GlobalTheory_topologicalKrullDim_eq_of_isEmbedding
import Theorems.hex_bc.hex_46.Thm_GlobalTheory_topologicalKrullDim_le_of_forall_exists_isOpen
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_44.hex_17.Thm_ReciprocityTheory_AnForm_R_WData_isEmbedding
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_5d.hex_af.Thm_ReciprocityTheory_CA_height_eq_of_isMaximal_of_trdeg_eq_field
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_77.hex_7c.Thm_ReciprocityTheory_L2DbarEstimates_Ck_continuous
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_d4.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_continuous


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.CA (IsCM)
open GlobalTheory.Adelic (cutIdeal mem_support_cutIdeal)
open GlobalTheory.QCoh GlobalTheory.Vanishing RingTheory.Sequence
open GlobalTheory GlobalTheory.ProperCut
variable {k : Type} [Field k] {X : Scheme.{0}} (f : X ⟶ Sp k)
namespace GlobalTheory.ProperCut
theorem _root_.solution [IsIntegral X] [LocallyOfFiniteType f] {x : X} (hx : IsClosed ({x} : Set X)) :
    ringKrullDim (X.presheaf.stalk x) = topologicalKrullDim X := by
  refine le_antisymm ?_ ?_
  · rw [ringKrullDim_stalk_eq_coheight]
    exact (Order.coheight_le_krullDim x).trans (Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := X))).ge
  obtain ⟨A, _, _, _, _, _, j, _, ⟨q, rfl⟩, -, hA⟩ := exists_affine_chart_trdeg_eq f x
  obtain ⟨d, -, hd⟩ := exists_ringKrullDim_eq_and_trdeg_eq k A
  have hq : q.asIdeal.IsMaximal := (PrimeSpectrum.isClosed_singleton_iff_isMaximal q).1 (by
    have := hx.preimage j.continuous
    rwa [← Set.image_singleton, Set.preimage_image_eq _ j.isOpenEmbedding.injective] at this)
  rw [ringKrullDim_eq_of_ringEquiv (asIso (j.stalkMap q)).commRingCatIsoToRingEquiv,
    ringKrullDim_eq_of_ringEquiv (Spec.stalkIso (.of A) q).commRingCatIsoToRingEquiv,
    IsLocalization.AtPrime.ringKrullDim_eq_height q.asIdeal (Localization.AtPrime q.asIdeal),
    ReciprocityTheory.CA.height_eq_of_isMaximal_of_trdeg_eq_field d hd]
  refine topologicalKrullDim_le_of_forall_exists_isOpen fun y => ?_
  obtain ⟨B, _, _, _, _, _, i, _, hy, -, hB⟩ := exists_affine_chart_trdeg_eq f y
  refine ⟨_, i.isOpenEmbedding.isOpen_range, hy, ?_⟩
  rw [topologicalKrullDim_eq_of_isEmbedding i.isOpenEmbedding.isEmbedding rfl]
  exact ((PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim (R := B)).trans
    (ringKrullDim_eq_of_trdeg_eq k B (hB.trans (hA.symm.trans hd)))).le
end GlobalTheory.ProperCut
