-- Prove2me | solution 1 for GlobalTheory.EtC.ClsSpec.exists_kum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:17:03.051124+00:00
-- url     : https://prove2.me/submissions/40fa827d-9b54-4d95-8bf2-29ca89f11f21

import Mathlib
import Definitions.hex_36.hex_2c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PullHlComp
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_67.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPropertyCalculusRulesStatement
import Definitions.hex_e0.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafSectionsExtAndGlueStatement
import Definitions.hex_12.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCochainEvalOnSimplexBasicPropertiesStatement
import Definitions.hex_ef.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCochainEvEqOfNaturalStatement
import Definitions.hex_9d.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCochainEvalOnSimplexDifferentialValuesStatement
import Definitions.hex_ed.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPrimitiveRootAndRootsOfUnityStatement
import Definitions.hex_25.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEtaleCocycleFirstChernClassTateTwist
import Theorems.hex_12.hex_35.Thm_GlobalTheory_EtC_ClsSpec_smap_zero
import Theorems.hex_2c.hex_13.Thm_GlobalTheory_EtC_ClsSpec_exists_single
import Theorems.hex_c8.hex_99.Thm_P2M_GlobalTheory_EtC_ClsSpec___eq_zero_ada308ec5345
import Theorems.hex_1c.hex_e7.Thm_GlobalTheory_EtC_ClsSpec_umap_comp
import Theorems.hex_37.hex_81.Thm_GlobalTheory_EtC_ClsSpec_unit_res
import Theorems.hex_ba.hex_1e.Thm_GlobalTheory_EtC_ClsSpec_exists_d_family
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
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex
open GlobalTheory GlobalTheory.EtC
open GlobalTheory.EtC.ClsSpec
variable {R : Type} [CommRing R]
variable {q : ℕ} {t : ∀ U : Scheme.{0}, (Γ(U, ⊤))ˣ → Sec ((res _ (tw q 1)).X 0) U}
namespace GlobalTheory.EtC.ClsSpec
theorem _root_.solution [NeZero q] (ht : IsKum q t) {X : Scheme.{0}} (hX : IsUnit (q : Γ(X, ⊤))) (u : (Γ(X, ⊤))ˣ) :
    ∃ γ : Cocycle ((chains (ZMod q)).obj (sch.obj X)) (res _ (tw q 1)) 1,
    (∀ (U : Scheme.{0}) (x : U ⟶ X), ev γ.1 1 0 (by simp) U x = 0) ∧
    ∀ (U : Scheme.{0}) (x : U ⟶ X) (v : (Γ(U, ⊤))ˣ), v ^ q = Units.map x.appTop.hom.toMonoidHom u →
      ev γ.1 0 1 (by simp) U x = Sec.map ((res _ (tw q 1)).d 0 1) (t U v) := by
  obtain ⟨b, hb, hd, hv⟩ := exists_d_family ht (E := sch.obj X) (p := 0) (fun U (x : U ⟶ X) => unit_res x hX)
    (fun U (x : U ⟶ X) => umap x u) (fun V U g (x : U ⟶ X) => umap_comp g x u)
  obtain ⟨α, h₁, h₂⟩ := exists_single (I := res _ (tw q 1)) (n := 1) 0 1 (by simp) b hb
  refine ⟨Cocycle.mk α 2 rfl (δ_eq_zero (m := 2) rfl α (fun U x => ?_) (fun U p s t hs ht x => ?_)),
    fun U x => h₂ 1 0 _ U x one_ne_zero, fun U x v h => (h₁ U x).trans (hv U x v h)⟩
  · rw [h₁, hd]
  · rw [h₂ _ _ _ _ _ (Nat.succ_ne_zero p), smap_zero, zero_add]
    cases p with
    | zero =>
      obtain rfl : t = 1 := by omega
      have hf : b U (x.face 0) = b U (x.face 1) := rfl
      rw [Fin.sum_univ_two, h₁, h₁, hf]
      simp
    | succ p =>
      rw [Finset.sum_eq_zero fun i _ => by rw [h₂ _ _ _ _ _ (Nat.succ_ne_zero p), smul_zero], smul_zero]
end GlobalTheory.EtC.ClsSpec
