-- Prove2me | solution 1 for GlobalTheory.CechOne.pull_sch_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T15:05:35.073148+00:00
-- url     : https://prove2.me/submissions/ae09da31-941c-4a12-bac4-8624c8933e93

import Mathlib
import Definitions.hex_f9.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlternatingSumThreeTerms
import Definitions.hex_44.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimplicialCochainClassesBasicPropertiesStatement
import Definitions.hex_fd.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyPullbackEqZeroOfCechOneCocycle
import Theorems.hex_57.hex_c3.Thm_GlobalTheory_CechOne_cechDiag_aug
import Theorems.hex_ad.hex_c4.Thm_GlobalTheory_CechOne_isCls_zero_deg_one
import Theorems.hex_04.hex_66.Thm_P2M_GlobalTheory_CechOne_cechDiag___0e2f698a597b
import Theorems.hex_b9.hex_7f.Thm_GlobalTheory_EtC_isCls_basic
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
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex Simplicial TensorProduct GlobalTheory.EtC GlobalTheory.CechOne
noncomputable section
open GlobalTheory GlobalTheory.CechOne
namespace GlobalTheory.CechOne
theorem _root_.solution (R : Type) [CommRing R] (F : Shv R) {Y X : Scheme.{0}} (f : Y ⟶ X)
    (s : (free R).obj ((cech f).obj (op ⦋1⦌)) ⟶ F) (hs : cobd s = 0) (x : H R (sch.obj X) F ((1 : ℕ) : ℤ))
    (hx : IsCls s (pull R (cechAug f) F ((1 : ℕ) : ℤ) x)) : pull R (sch.map f) F ((1 : ℕ) : ℤ) x = 0 := by
  have hc := congrArg (fun t => (free R).map ((cechDiag f).app (op ⦋2⦌)) ≫ t) hs
  simp only [cobd, Preadditive.comp_sum, Preadditive.comp_zsmul, ← Functor.map_comp_assoc, cechDiag_δ,
    comp_zero] at hc
  have hc' : ((free R).map ((cechDiag f).app (op ⦋1⦌)) ≫ s : (free R).obj ((sch.obj Y).obj (op ⦋2⦌)) ⟶ F) = 0 := by
    simpa [Fin.sum_univ_succ] using hc
  have hd : (free R).map ((cechDiag f).app (op ⦋1⦌)) ≫ s = 0 := hc'
  have key := (isCls_basic R F (cech f) 1).2.2.2.2 (sch.obj Y) (cechDiag f) s _ hx
  rw [hd] at key
  have h0 := (isCls_basic R F (sch.obj Y) 1).2.2.1 0 _ 0 key (isCls_zero_deg_one R F _)
  rw [← cechDiag_aug f]
  unfold pull HK.pull HK.pre cpre at h0 ⊢
  refine Eq.trans ?_ h0
  obtain ⟨z, rfl⟩ := CohomologyClass.mk_surjective x
  simp only [CohomologyClass.descAddMonoidHom_cohomologyClass, AddMonoidHom.mk'_apply]
  unfold zcomp
  congr 1
  ext1
  simp [Functor.map_comp, Cochain.ofHom_comp, Cochain.comp_assoc_of_first_is_zero_cochain]
end GlobalTheory.CechOne
