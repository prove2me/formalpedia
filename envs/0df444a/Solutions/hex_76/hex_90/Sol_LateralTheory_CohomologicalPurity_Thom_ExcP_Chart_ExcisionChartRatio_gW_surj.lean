-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Thom.ExcP.Chart.ExcisionChartRatio.gW_surj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:13:19.870107+00:00
-- url     : https://prove2.me/submissions/2ad4cb04-9715-4133-b6ae-1f83d8bf37a7

import Definitions.hex_56.hex_53.Def_Development_EtaleCohomology_CohomologicalPurity_LeafWCechRec
import Definitions.hex_c3.hex_bf.Def_Development_EtaleCohomology_CohomologicalPurity_WeightedVectorLaurentEvalHomTOne
import Theorems.hex_ec.hex_60.Thm_LateralTheory_CohomologicalPurity_Thom_ExcP_Chart_ExcisionChartRatio_ofS_comp_spec
import Theorems.hex_fc.hex_b7.Thm_LateralTheory_CohomologicalPurity_Thom_ExcP_Chart_ExcisionChartRatio_pr_mk
import Theorems.hex_2b.hex_c3.Thm_LateralTheory_CohomologicalPurity_Thom_ExcP_Chart_ExcisionChartRatio_mul_eq_mul_unit_inv_mul_mul_of_isUnit
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom LateralTheory.CohomologicalPurity.Thom.ExcP LateralTheory.CohomologicalPurity.Thom.ExcP.Chart LateralTheory.CohomologicalPurity.Thom.ExcP.Chart.ExcisionChartRatio
variable {d : ℕ}
variable {R : Type} [CommRing R]
namespace LateralTheory.CohomologicalPurity.Thom.ExcP.Chart.ExcisionChartRatio
theorem _root_.solution (n : ℕ) (U : Scheme.{0}ᵒᵖ)
    (y : Fin (n + 1) → (yoneda.obj (Spec (CommRingCat.of (LaurentPolynomial (AP d R))))).obj U)
    (z : (yoneda.obj (Spec (CommRingCat.of (AP d R)))).obj U)
    (hy : ∀ i, (yoneda.map (fW d R)).app U (y i) = z) :
    ∃ x, ∀ i, (gW d R).app U (((W d R).map (vtx n i).op).app U x) = y i := by
  have hC : ∀ i, (ofS (y i)).comp LaurentPolynomial.C = ofS z := fun i => by
    rw [← ofS_comp_spec]; exact congrArg ofS (hy i)
  let t : Fin (n + 1) → Γ(U.unop, ⊤) := fun i => ofS (y i) (LaurentPolynomial.T 1)
  have ht : ∀ i, IsUnit (t i) := fun i => (LaurentPolynomial.isUnit_T 1).map (ofS (y i))
  let e : Fin (d + 1) → Γ(U.unop, ⊤) := Fin.cons 1 (fun k => ofS z (MvPolynomial.X k))
  have hu : ∀ i, IsUnit (t i * e 0) := fun i => by
    simp only [e, Fin.cons_zero, mul_one]; exact ht i
  let v : Fin (n + 1) → WVec d U.unop := fun i =>
    ⟨⟨fun l => t i * e l, fun p => ⟨0, Nat.zero_le _, by rw [Scheme.basicOpen_of_isUnit _ (hu i)]; trivial⟩⟩, hu i⟩
  let ms : ∀ j : Fin n, v j.castSucc ⟶ v j.succ := fun j =>
    ⟨(ht j.castSucc).unit * (ht j.succ).unit⁻¹, fun l => by
      rw [Units.val_mul, IsUnit.unit_spec]; exact mul_eq_mul_unit_inv_mul_mul_of_isUnit _ _ _ (ht j.succ)⟩
  let chain : ComposableArrows (WVec d U.unop) n := ComposableArrows.mkOfObjOfMapSucc v ms
  obtain ⟨w, hw1, hw2⟩ := pr_mk (X := Wsp d) (Y := sp R) (op (SimplexCategory.mk n)) U chain
    (z ≫ Spec.map (CommRingCat.ofHom (MvPolynomial.C : R →+* AP d R)))
  refine ⟨w, fun i => ?_⟩
  have e1 : cW w = chain := hw1
  have e2 : sW w = z ≫ Spec.map (CommRingCat.ofHom (MvPolynomial.C : R →+* AP d R)) := hw2
  change toS (ghom ((cW (((W d R).map (vtx n i).op).app U w)).obj 0) (ofS (sW (((W d R).map (vtx n i).op).app U w)))) = y i
  rw [cW_natn, sW_natn, e1, e2, ofS_comp_spec]
  change toS (ghom (v i) ((ofS z).comp MvPolynomial.C)) = y i
  conv_rhs => rw [← toS_ofS (y i)]
  congr 1
  apply laurent_ext
  · rw [ghom_C, hC i]
    apply MvPolynomial.ringHom_ext
    · intro a; simp [rhom]
    · intro k
      rw [rhom, MvPolynomial.eval₂Hom_X']
      apply ratio_unique
      change ofS z (MvPolynomial.X k) * (t i * e 0) = t i * e k.succ
      simp only [e, Fin.cons_zero, Fin.cons_succ]; ring
  · rw [weighted_vector_laurent_eval_hom_T_one]
    change t i * e 0 = t i
    simp only [e, Fin.cons_zero, mul_one]
end LateralTheory.CohomologicalPurity.Thom.ExcP.Chart.ExcisionChartRatio
