-- Prove2me | solution 1 for UpperTheory.Gal.KunnethLefschetz.ringL_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:53:12.900034+00:00
-- url     : https://prove2.me/submissions/ca4bb350-02b4-4ef9-bd1e-dc9e51946fe8

import Definitions.hex_4d.hex_7c.Def_Development_EtaleCohomology_EtaleTrace_LRingPf
import Definitions.hex_ff.hex_7d.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_BasisOne
import Definitions.hex_90.hex_a9.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_PRingL
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_e2.hex_63.Thm_LateralTheory_EtaleTrace_LRingPf_assoc_cc
import Theorems.hex_0c.hex_91.Thm_LateralTheory_EtaleTrace_LRingPf_comm_cc
import Theorems.hex_7b.hex_9d.Thm_LateralTheory_EtaleTrace_LRingPf_cupQ_tmul
import Theorems.hex_79.hex_cc.Thm_LateralTheory_EtaleTrace_LRingPf_cupV_eq
import Theorems.hex_2e.hex_fa.Thm_LateralTheory_EtaleTrace_LRingPf_ext1
import Theorems.hex_16.hex_a0.Thm_LateralTheory_EtaleTrace_LRingPf_ext2
import Theorems.hex_67.hex_2b.Thm_LateralTheory_EtaleTrace_LRingPf_isCup_cupQ
import Theorems.hex_7f.hex_12.Thm_LateralTheory_EtaleTrace_LRingPf_oneV_eq
import Theorems.hex_75.hex_41.Thm_LateralTheory_EtaleTrace_LRingPf_one_cc
import Theorems.hex_43.hex_8e.Thm_LateralTheory_EtaleTrace_LRingPf_pb_tmul
import Theorems.hex_bd.hex_00.Thm_LateralTheory_EtaleTrace_LRingPf_pull_cc
import Theorems.hex_23.hex_23.Thm_LateralTheory_EtaleTrace_LRingPf_unit_pull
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
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.EtaleTrace LateralTheory.EtaleTrace.LRingPf
open scoped TensorProduct
open UpperTheory UpperTheory.Gal UpperTheory.Gal.KunnethLefschetz
namespace UpperTheory.Gal.KunnethLefschetz
theorem _root_.solution : RingL := by
  unfold RingL
  intro hI l _
  have h11 := hI.a11
  have h6n := hI.a6nat
  have h6r := hI.a6ring
  have hone : ∀ X : Scheme.{0}, IsUnit (l : Γ(X, ⊤)) → ∀ (n : ℤ) (u : V l X n),
      cupV l X (zero_add n) (oneV l X) u = u := by
    intro X hl n u
    rw [cupV_eq l h11, oneV_eq l h11 X hl]
    have key : cupQ l h11 X (zero_add n) ((1 : ℚ_[l]) ⊗ₜ z0 l h11 X hl) = LinearMap.id := by
      apply ext1; intro x
      rw [cupQ_tmul, LinearMap.id_apply]
      congr 1
      exact Subtype.ext (funext fun j => one_cc h6r (inv_of l X hl j) (x.1 j))
    rw [key, LinearMap.id_apply]
  have hcomm : ∀ (X : Scheme.{0}) (n m r : ℤ) (h : n + m = r) (h' : m + n = r) (u : V l X n) (v : V l X m),
      cupV l X h u v = (n * m).negOnePow • cupV l X h' v u := by
    intro X n m r h h' u v
    simp only [cupV_eq l h11]
    have key : cupQ l h11 X h = (((n * m).negOnePow : ℤˣ) : ℤ) • (cupQ l h11 X h').flip := by
      apply LateralTheory.EtaleTrace.LRingPf.ext2; intro x y
      rw [LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.flip_apply, cupQ_tmul, cupQ_tmul]
      have e := map_zsmul (TensorProduct.mk ℤ_[l] ℚ_[l] (Hl l (sch.obj X) r 0) (1 : ℚ_[l]))
        (((n * m).negOnePow : ℤˣ) : ℤ) (cupL l (sch.obj X) h' h11 y x)
      simp only [TensorProduct.mk_apply] at e
      rw [← e]
      congr 1
      exact Subtype.ext (funext fun j => (comm_cc h h6r h' (x.1 j) (y.1 j)).trans rfl)
    rw [key, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.flip_apply, Units.smul_def]
  refine ⟨fun X n m r h => ?_, fun {Y X} f n m r h u v => ?_, fun X hl => ?_, hone, fun X hl n u => ?_,
    fun {Y X} f hl => ?_, fun X n m r s t w h1 h2 h3 h4 u v z => ?_, hcomm⟩
  · rw [cupV_eq l h11]; exact isCup_cupQ l h11 X h
  · rw [cupV_eq l h11 X, cupV_eq l h11 Y]
    have key : (cupQ l h11 X h).compr₂ (pb l f r) = (cupQ l h11 Y h).compl₁₂ (pb l f n) (pb l f m) := by
      apply LateralTheory.EtaleTrace.LRingPf.ext2; intro x y
      simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply]
      rw [cupQ_tmul, pb_tmul, pb_tmul, pb_tmul, cupQ_tmul]
      congr 1
      exact Subtype.ext (funext fun j => pull_cc h h6n (sch.map f) (x.1 j) (y.1 j))
    exact LinearMap.congr_fun₂ key u v
  · exact ⟨z0 l h11 X hl, fun j => rfl, oneV_eq l h11 X hl⟩
  · rw [hcomm X n 0 n (add_zero n) (zero_add n) u (oneV l X), hone X hl n u, mul_zero,
      Int.negOnePow_zero, one_smul]
  · rw [oneV_eq l h11 X hl, oneV_eq l h11 Y (unit_pull l f hl), pb_tmul]
    congr 1
    exact Subtype.ext (funext fun j => (h6n (l ^ j)).2.1 (sch.map f) (inv_of l X hl j))
  · simp only [cupV_eq l h11]
    have key : ∀ z, (cupQ l h11 X h1).compr₂ ((cupQ l h11 X h2).flip z) =
        (cupQ l h11 X h4).compl₂ ((cupQ l h11 X h3).flip z) := by
      intro z; apply LateralTheory.EtaleTrace.LRingPf.ext2; intro x y
      simp only [LinearMap.compr₂_apply, LinearMap.compl₂_apply, LinearMap.flip_apply]
      rw [cupQ_tmul]
      have k2 : cupQ l h11 X h2 ((1 : ℚ_[l]) ⊗ₜ cupL l (sch.obj X) h1 h11 x y) =
          (cupQ l h11 X h4 ((1 : ℚ_[l]) ⊗ₜ x)).comp (cupQ l h11 X h3 ((1 : ℚ_[l]) ⊗ₜ y)) := by
        apply ext1; intro w
        rw [LinearMap.comp_apply, cupQ_tmul, cupQ_tmul, cupQ_tmul]
        congr 1
        exact Subtype.ext (funext fun j => assoc_cc h6r h1 h2 h3 h4 (x.1 j) (y.1 j) (w.1 j))
      exact LinearMap.congr_fun k2 z
    exact LinearMap.congr_fun₂ (key z) u v
end UpperTheory.Gal.KunnethLefschetz
