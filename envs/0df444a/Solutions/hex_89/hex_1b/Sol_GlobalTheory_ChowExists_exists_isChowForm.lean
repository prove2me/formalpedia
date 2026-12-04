-- Prove2me | solution 1 for GlobalTheory.ChowExists.exists_isChowForm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T07:02:27.841658+00:00
-- url     : https://prove2.me/submissions/acfdc449-8c36-4484-bb0d-286535657bee

import Mathlib
import Definitions.hex_bb.hex_20.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsMultiHomogeneousFixFirstBlock_b3ed944b577456bc
import Definitions.hex_7b.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsChowFormOfHomogeneousPrimeKrullDim
import Definitions.hex_b4.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealQuotientHilbertPolyConeIdealEqFieldDegree
import Definitions.hex_ab.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FieldDegreeLeChowFormDegreeAlgebraicPoint
import Definitions.hex_9a.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChowFormDegreeLeFieldDegreeAlgebraicPoint
import Definitions.hex_93.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealQuotientHilbertPolyMapBaseChange
import Definitions.hex_92.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPrimeMapRationalFunctionsGenericLinearFormNotM
import Definitions.hex_e0.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPrimeSaturationGenericHyperplaneSection
import Definitions.hex_32.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHomogeneousAndHilbertPolyEqOfPrimeInSaturation
import Definitions.hex_89.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsChowFormGenericHyperplaneSection
import Definitions.hex_67.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChowFormIntExistsAndChowFormExists
import Theorems.hex_e9.hex_07.Thm_GlobalTheory_ChowExists_isHomogeneous_of_component
import Theorems.hex_4f.hex_86.Thm_GlobalTheory_ChowExists_exists_X_notMem
import Theorems.hex_83.hex_a5.Thm_GlobalTheory_ChowExists_exists_isChowFormInt
import Theorems.hex_bf.hex_41.Thm_GlobalTheory_ChowExists_comap_map_eq
import Theorems.hex_3e.hex_35.Thm_GlobalTheory_BorelAlg_Equivariant_isHomogeneous
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_75.hex_db.Thm_GlobalTheory_ChowHt_IsChowFormCycle_homog
import Theorems.hex_1f.hex_30.Thm_GlobalTheory_ChowHt_IsChowFormCycle_ne_zero
import Theorems.hex_c4.hex_3d.Thm_GlobalTheory_ChowHt_IsChowFormCycle_zero_iff_of_isAlgClosed
import Theorems.hex_d1.hex_2a.Thm_GlobalTheory_ChowHt_IsChowFormInt_isChowForm
import Theorems.hex_7a.hex_b8.Thm_GlobalTheory_ChowHt_IsChowFormInt_zero_iff_of_isAlgClosed
import Theorems.hex_52.hex_2c.Thm_GlobalTheory_Chow_IsBlockHomogeneous_isHomogeneous
import Theorems.hex_2e.hex_46.Thm_GlobalTheory_Chow_exists_eq_C_mul_of_dvd
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_2d.hex_a5.Thm_GlobalTheory_HilbBaseChange_idealHilbertPoly_map
import Theorems.hex_0e.hex_2c.Thm_GlobalTheory_degree_idealHilbertPoly_eq_of_isPrime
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
set_option autoImplicit false
open GlobalTheory GlobalTheory.ChowExists
open MvPolynomial GlobalTheory.ChowHt GlobalTheory.CompHt
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type} [Field K] {N : ℕ}
namespace GlobalTheory.ChowExists
theorem _root_.solution [CharZero K] {I : Ideal (MvPolynomial (Fin N) K)}
    (hI : I.IsHomogeneous (homogeneousSubmodule (Fin N) K))
    (hp : (I.map (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) :
      MvPolynomial (Fin N) K →+* MvPolynomial (Fin N) (AlgebraicClosure K))).IsPrime) {D : ℕ}
    (hD : ringKrullDim (MvPolynomial (Fin N) K ⧸ I) = (D + 1 : ℕ)) :
    ∃ f : MvPolynomial (Fin (D + 1) × Fin N) K, IsChowForm I D (hilbertDegree I) f := by
  have hpI : I.IsPrime := by
    rw [← comap_map_eq (L := AlgebraicClosure K) I]
    exact Ideal.comap_isPrime _ _
  obtain ⟨f, hf⟩ := exists_isChowFormInt hpI hI hD
  refine ⟨f, hf.isChowForm ?_⟩
  obtain ⟨hE, hEH⟩ := GlobalTheory.HilbBaseChange.idealHilbertPoly_map K (AlgebraicClosure K) N I
    (fun g hg n => homogeneousComponent_mem_of_mem hI hg n)
  have hE' := isHomogeneous_of_component hE
  obtain ⟨j, hj⟩ := exists_X_notMem hf
  obtain ⟨e, he⟩ := exists_ringKrullDim_quotient_eq_succ hE' (i := j) (fun h => hj (by
    rw [← comap_map_eq (L := AlgebraicClosure K) I, Ideal.mem_comap, map_X]
    exact h))
  have h1 := degree_idealHilbertPoly_eq_of_isPrime hE' he
  rw [hEH, degree_idealHilbertPoly_eq_of_isPrime hI hD] at h1
  obtain rfl : D = e := by exact_mod_cast h1
  obtain ⟨f', hf'⟩ := exists_isChowFormInt hp hE' he
  rw [hilbertDegree, hEH, ← hilbertDegree] at hf'
  have hdvd : f' ∣ map (algebraMap K (AlgebraicClosure K)) f := hf'.dvd_of_forall_aeval_eq_zero fun u hu => by
    obtain ⟨y, hy, h2, h3⟩ := (hf'.zero_iff u).1 hu
    rw [aeval_map_algebraMap]
    refine (hf.zero_iff_of_isAlgClosed hI u).2 ⟨y, hy, fun g hg => ?_, h3⟩
    have := h2 _ (Ideal.mem_map_of_mem _ hg)
    rwa [aeval_map_algebraMap] at this
  have hF0 : map (algebraMap K (AlgebraicClosure K)) f ≠ 0 := fun h =>
    hf.ne_zero (map_injective _ (algebraMap K (AlgebraicClosure K)).injective (h.trans (map_zero _).symm))
  have hFh := ((isMultiHomogeneous_iff_block.1 hf.homog).isHomogeneous).map (algebraMap K (AlgebraicClosure K))
  have hfh := (isMultiHomogeneous_iff_block.1 hf'.homog).isHomogeneous
  obtain ⟨c, hc, hcf⟩ := GlobalTheory.Chow.exists_eq_C_mul_of_dvd hF0 hdvd
    (by rw [hFh.totalDegree hF0, hfh.totalDegree hf'.ne_zero])
  rw [hcf]
  exact (hf'.C_mul hc).irred
end GlobalTheory.ChowExists
