-- Prove2me | solution 1 for GlobalTheory.DualWeyl.mem_nabla_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T00:49:00.643702+00:00
-- url     : https://prove2.me/submissions/55be9ad9-3673-4d39-9e70-d16365b0da40

import Mathlib
import Definitions.hex_61.hex_5d.Def_Formalism_SatakeDualWeyl_DualWeylRepApply
import Definitions.hex_28.hex_b2.Def_Formalism_HarderNarasimhan_StatementPl
import Definitions.hex_60.hex_bb.Def_Formalism_LocalRingCardinality_DataArith
import Definitions.hex_68.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeHasBasisAtEveryFinitePlace
import Definitions.hex_53.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ActPMemLocPNabStdOfIsBasisAt
import Definitions.hex_45.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IntegralConjInnerMulInnerOfIsEmptyEquiv
import Definitions.hex_5d.hex_55.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsUnitaryMulTriangular
import Theorems.hex_c9.hex_16.Thm_GlobalTheory_DualWeyl_coeff_colAct_diagonal
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_aa.hex_cb.Thm_Formalism_GradedWeylDivisibility_dualWeylPoint
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain MeasureTheory
open Formalism.GradedWeylDivisibility (dualWeyl rowAct initMinor lpMinor hw shapeDeg colW initW nuNext ssIdx)
open scoped Matrix ComplexConjugate InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.DualWeyl
variable {N : ℕ}
variable {R S : Type} [CommRing R] [CommRing S]
namespace GlobalTheory.DualWeyl
theorem _root_.solution [IsDomain R] [Infinite R] {la : Fin N → ℕ} {f : Pol N R} :
    f ∈ nabla la R ↔ ∀ b : Matrix (Fin N) (Fin N) R, b.BlockTriangular id → (∀ i, b i i ≠ 0) →
      colAct b f = diagChar la b • f := by
  classical
  refine ⟨fun hf b hb _ => colAct_of_mem hf b hb, fun h => ?_⟩
  rw [Formalism.GradedWeylDivisibility.dualWeylPoint R N N la f]
  constructor
  · intro m hm
    have h1 : ∀ t : Fin N → R, ∏ s, t s ^ (Finsupp.weight (colW N N) m s + 1) = ∏ s, t s ^ (la s + 1) := by
      intro t
      by_cases ht : ∀ s, t s ≠ 0
      · have h2 := congrArg (coeff m) (h (Matrix.diagonal t) (Matrix.blockTriangular_diagonal t) (by simpa using ht))
        rw [coeff_colAct_diagonal, coeff_smul, smul_eq_mul] at h2
        have h3 := mul_right_cancel₀ hm h2
        simp only [pow_succ, Finset.prod_mul_distrib, h3, diagChar, Matrix.diagonal_apply_eq]
      · push Not at ht
        obtain ⟨s, hs⟩ := ht
        rw [Finset.prod_eq_zero (Finset.mem_univ s) (by simp [hs]),
          Finset.prod_eq_zero (Finset.mem_univ s) (by simp [hs])]
    have h4 : (monomial (Finsupp.equivFunOnFinite.symm fun s => Finsupp.weight (colW N N) m s + 1) (1 : R)) =
        monomial (Finsupp.equivFunOnFinite.symm fun s => la s + 1) (1 : R) := by
      refine MvPolynomial.funext fun t => ?_
      rw [eval_monomial, eval_monomial, Finsupp.prod_fintype _ _ (by simp), Finsupp.prod_fintype _ _ (by simp)]
      simpa using h1 t
    have h5 := Finsupp.equivFunOnFinite.symm.injective (monomial_left_injective one_ne_zero h4)
    funext s
    simpa using congrFun h5 s
  · intro l j hlj c
    have hb : (1 + Matrix.single l j c : Matrix (Fin N) (Fin N) R).BlockTriangular id := by
      intro p q hpq
      have hpq' : q < p := hpq
      rw [Matrix.add_apply, Matrix.one_apply_ne hpq'.ne', zero_add, Matrix.single_apply_of_ne]
      rintro ⟨rfl, rfl⟩
      exact absurd hlj hpq'.not_gt
    have hd : ∀ i, (1 + Matrix.single l j c : Matrix (Fin N) (Fin N) R) i i = 1 := by
      intro i
      rw [Matrix.add_apply, Matrix.one_apply_eq, Matrix.single_apply_of_ne, add_zero]
      rintro ⟨rfl, rfl⟩
      exact absurd hlj (lt_irrefl _)
    have h1 := h _ hb (fun i => by rw [hd]; exact one_ne_zero)
    have h2 : Formalism.GradedWeylDivisibility.colAdd R l j c = colAct (1 + Matrix.single l j c) := by
      apply MvPolynomial.algHom_ext
      intro v
      simp only [Formalism.GradedWeylDivisibility.colAdd, colAct, aeval_X, Matrix.add_apply, map_add, mul_add, Finset.sum_add_distrib,
        Matrix.one_apply, Matrix.single_apply]
      by_cases hv : v.2 = j
      · subst hv
        simp [apply_ite C, mul_comm]
      · simp [apply_ite C, hv, Ne.symm hv]
    rw [h2, h1]
    simp [diagChar, hd]
end GlobalTheory.DualWeyl
