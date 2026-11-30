-- Prove2me | solution 1 for GlobalTheory.EtC.ClsSpec.exists_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:14:32.226263+00:00
-- url     : https://prove2.me/submissions/e6768985-52ce-427d-890b-55754431cd82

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
import Theorems.hex_7a.hex_1a.Thm_GlobalTheory_EtC_ClsSpec_res_zero
import Theorems.hex_9c.hex_8e.Thm_GlobalTheory_EtC_ClsSpec_res_map
import Theorems.hex_3b.hex_1d.Thm_GlobalTheory_EtC_ClsSpec_loc_mono
import Theorems.hex_e3.hex_af.Thm_GlobalTheory_EtC_ClsSpec_sep
import Theorems.hex_06.hex_56.Thm_GlobalTheory_EtC_ClsSpec_glue_family
import Theorems.hex_87.hex_4d.Thm_GlobalTheory_EtC_ClsSpec_res_resGen
import Theorems.hex_3b.hex_e7.Thm_GlobalTheory_EtC_ClsSpec_d_resGen
import Theorems.hex_ff.hex_7d.Thm_GlobalTheory_EtC_ClsSpec_resGen_zero_eq
import Theorems.hex_64.hex_28.Thm_GlobalTheory_EtC_ClsSpec_exists_cocycle_zero
import Theorems.hex_36.hex_52.Thm_GlobalTheory_EtC_PrimLoc_loc_mono
import Theorems.hex_49.hex_c6.Thm_GlobalTheory_EtC_loc_mono
import Theorems.hex_bb.hex_df.Thm_GlobalTheory_T_etaleLocal_primitiveRoot_and_roots_of_unity
import Theorems.hex_30.hex_a2.Thm_GlobalTheory_T_etaleLocal_property_calculus_rules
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
namespace GlobalTheory.EtC.ClsSpec
theorem _root_.solution (q : ℕ) (E : Spc) (hE : Inv q E) : ∃ α : Cocycle ((chains (ZMod q)).obj E) (res _ (tw q 0)) 0,
    ∀ (U : Scheme.{0}) (x : Sx E 0 U) (ζ : Prim q Γ(U, ⊤)), ev α.1 0 0 (by simp) U x = resGen 0 ζ := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · refine ⟨0, fun U x ζ => ?_⟩
    have hU : IsEmpty U := by
      by_contra h
      have : Nonempty U := not_isEmpty_iff.1 h
      have : Nonempty (⊤ : U.Opens) := ⟨⟨this.some, trivial⟩⟩
      exact not_isUnit_zero (Nat.cast_zero (R := Γ(U, ⊤)) ▸ ζ.2.1)
    exact sep (GlobalTheory.T.etaleLocal_property_calculus_rules.2.2.2.2.2.2 U _)
  have : NeZero q := ⟨hq.ne'⟩
  have hloc : ∀ (U : Scheme.{0}) (_ : Sx E 0 U), Loc U fun V _ => Nonempty (Prim q Γ(V, ⊤)) :=
    fun U x => (GlobalTheory.T.etaleLocal_primitiveRoot_and_roots_of_unity q U).1 (hE U ⟨x⟩)
  obtain ⟨a, ha, hs⟩ := glue_family ((res _ (tw q 0)).X 0) (E := E) (p := 0) (fun U _ s => ∃ ζ, s = resGen 0 ζ)
    (fun U x => loc_mono (hloc U x) fun V g ⟨ζ⟩ => ⟨_, ζ, rfl⟩)
    (by rintro V U g x s ⟨ζ, rfl⟩; exact ⟨_, res_resGen 0 g ζ⟩)
    (by rintro U x s s' ⟨ζ, rfl⟩ ⟨ξ, rfl⟩; exact resGen_zero_eq _ _)
  obtain ⟨α, hα⟩ := exists_cocycle_zero a ha (fun U x => sep (loc_mono (hloc U x) fun V g ⟨ζ⟩ => by
      rw [res_map, ha, hs V _ _ ⟨ζ, rfl⟩, d_resGen, res_zero]))
    (fun U y => sep (loc_mono (hloc U (y.face 0)) fun V g ⟨ζ⟩ => by
      rw [ha, ha, hs V _ _ ⟨ζ, rfl⟩, hs V _ _ ⟨ζ, rfl⟩]))
  exact ⟨α, fun U x ζ => (hα U x).trans (hs U x _ ⟨ζ, rfl⟩)⟩
end GlobalTheory.EtC.ClsSpec
