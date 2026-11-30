-- Prove2me | solution 1 for GlobalTheory.EtC.KumUnit.glue_family
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T01:46:20.893635+00:00
-- url     : https://prove2.me/submissions/63640339-4c6b-49fb-9000-0e0d5d51610f

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_18.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImageCochainExists
import Definitions.hex_86.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubsingletonSecOfSubsingleton
import Definitions.hex_93.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KummerClassOfUnitCocycleNaturalAdditiveStatement
import Definitions.hex_42.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafSectionsGlueOfLocallyUniqueStatement
import Definitions.hex_9c.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEtaleLocalRootOfUnitOfKummerStatement
import Definitions.hex_f0.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KummerSplittingDifferenceMulRootOfUnityStatement
import Definitions.hex_d4.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KummerConnectingUnitClassEqKummerClass
import Theorems.hex_57.hex_b5.Thm_GlobalTheory_EtC_KumUnit_res_comp
import Theorems.hex_9b.hex_7f.Thm_GlobalTheory_EtC_KumUnit_res_sub
import Theorems.hex_72.hex_cf.Thm_P2M_GlobalTheory_EtC_KumUnit_map_sub__f3ee1544c1dc
import Theorems.hex_3e.hex_e1.Thm_GlobalTheory_EtC_KumUnit_loc_mono
import Theorems.hex_f1.hex_e0.Thm_GlobalTheory_EtC_KumUnit_sec_eq_of_loc
import Theorems.hex_60.hex_ac.Thm_GlobalTheory_EtC_KumUnit_unitSec_res
import Theorems.hex_67.hex_43.Thm_GlobalTheory_EtC_KumUnit_units_map_comp
import Theorems.hex_23.hex_f0.Thm_GlobalTheory_EtC_KumUnit_isUnit_q_res
import Theorems.hex_66.hex_be.Thm_GlobalTheory_EtC_KumUnit_pi_unitSec
import Theorems.hex_b7.hex_cb.Thm_GlobalTheory_EtC_KumUnit_glue_sections
import Theorems.hex_b9.hex_01.Thm_GlobalTheory_EtC_KumUnit_roots_loc
import Theorems.hex_19.hex_1e.Thm_GlobalTheory_EtC_KumUnit_D_inv
import Theorems.hex_3b.hex_1d.Thm_GlobalTheory_EtC_ClsSpec_loc_mono
import Theorems.hex_aa.hex_37.Thm_GlobalTheory_EtC_ClsSpec_map_res
import Theorems.hex_e3.hex_52.Thm_GlobalTheory_EtC_ClsSpec_res_comp
import Theorems.hex_c7.hex_a1.Thm_GlobalTheory_EtC_ClsSpec_res_sub
import Theorems.hex_59.hex_14.Thm_GlobalTheory_EtC_CupSpec_map_res
import Theorems.hex_5c.hex_94.Thm_GlobalTheory_EtC_KumRoots_res_comp
import Theorems.hex_d7.hex_fd.Thm_GlobalTheory_EtC_KumRoots_units_map_comp
import Theorems.hex_83.hex_94.Thm_GlobalTheory_EtC_KummerSplit_res_sub
import Theorems.hex_36.hex_52.Thm_GlobalTheory_EtC_PrimLoc_loc_mono
import Theorems.hex_27.hex_14.Thm_GlobalTheory_EtC_SecGlueLoc_res_comp
import Theorems.hex_b4.hex_ec.Thm_GlobalTheory_EtC_Stair_loc_mono
import Theorems.hex_cb.hex_b1.Thm_GlobalTheory_EtC_Stair_map_res
import Theorems.hex_7d.hex_5d.Thm_GlobalTheory_EtC_Stair_res_comp
import Theorems.hex_07.hex_6d.Thm_GlobalTheory_EtC_Stair_res_sub
import Theorems.hex_68.hex_3a.Thm_GlobalTheory_EtC_Tens_res_comp
import Theorems.hex_d7.hex_bf.Thm_GlobalTheory_EtC_TwMulInj_map_res
import Theorems.hex_39.hex_db.Thm_GlobalTheory_EtC_TwMulInj_res_comp
import Theorems.hex_e5.hex_af.Thm_GlobalTheory_EtC_TwMulSurj_loc_mono
import Theorems.hex_da.hex_b3.Thm_GlobalTheory_EtC_TwMulSurj_res_comp
import Theorems.hex_eb.hex_2c.Thm_GlobalTheory_EtC_kumT_spec
import Theorems.hex_49.hex_c6.Thm_GlobalTheory_EtC_loc_mono
import Theorems.hex_ac.hex_b8.Thm_GlobalTheory_TwMulOrder_loc_mono
import Theorems.hex_83.hex_16.Thm_GlobalTheory_TwSec_loc_mono
import Theorems.hex_e2.hex_73.Thm_GlobalTheory_TwSec_res_comp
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
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.KumUnit
open GlobalTheory.EtC.CupSpec
variable {R : Type} [CommRing R]
namespace GlobalTheory.EtC.KumUnit
theorem _root_.solution : ∀ (q : ℕ) [NeZero q] (κ : Tz q ⟶ Gm) (h0 : κ ≫ ((q : ℤ) • 𝟙 Gm) = 0),
    (∀ (U : Scheme.{0}) (ζ : Prim q Γ(U, ⊤)) (u : (Γ(U, ⊤))ˣ), (u : Γ(U, ⊤)) = ζ.1 →
      Sec.map κ (show Sec (Tz q) U from twGen 1 ζ) = unitSec u) →
    (∀ (U : Scheme.{0}), IsUnit (q : Γ(U, ⊤)) → ∀ b : Sec Gm U,
      Loc U fun V g => ∃ c : Sec Gm V, Sec.map ((q : ℤ) • 𝟙 Gm) c = Sec.res g b) →
    (∀ (U : Scheme.{0}), IsUnit (q : Γ(U, ⊤)) → Function.Bijective (Sec.map (cokernel.desc κ ((q : ℤ) • 𝟙 Gm) h0) (U := U))) →
    ∀ (φ : Gm ⟶ (res ℤ (Tz q)).X 0) (ψ : cokernel κ ⟶ (res ℤ (Tz q)).X 1),
      κ ≫ φ = resι ℤ (Tz q) → cokernel.π κ ≫ ψ = φ ≫ (res ℤ (Tz q)).d 0 1 →
    ∀ (X : Scheme.{0}) (u : (Γ(X, ⊤))ˣ) (c : Sec (cokernel κ) X), IsUnit (q : Γ(X, ⊤)) →
      Sec.map (cokernel.desc κ ((q : ℤ) • 𝟙 Gm) h0) c = unitSec u →
    ∀ g : ∀ U : Scheme.{0}, (U ⟶ X) → Sec ((res ℤ (Tz q)).X 1) U,
      (∀ (V U : Scheme.{0}) (h : V ⟶ U) (x : U ⟶ X), Sec.res h (g U x) = g V (h ≫ x)) →
      (∀ (U : Scheme.{0}) (x : U ⟶ X) (v : (Γ(U, ⊤))ˣ), v ^ q = Units.map x.appTop.hom.toMonoidHom u →
        g U x = Sec.map ((res ℤ (Tz q)).d 0 1) ((ρz q).app U 0 (kumT q U v))) →
    ∃ e : ∀ U : Scheme.{0}, (U ⟶ X) → Sec ((res ℤ (Tz q)).X 0) U,
      (∀ (V U : Scheme.{0}) (h : V ⟶ U) (x : U ⟶ X), Sec.res h (e U x) = e V (h ≫ x)) ∧
      ∀ (U : Scheme.{0}) (x : U ⟶ X), Sec.map ((res ℤ (Tz q)).d 0 1) (e U x) = Sec.res x (Sec.map ψ c) - g U x := by
  intro q _ κ h0 h2 h4 h5 φ ψ hφ hψ X u c hq hc g hgn hgk
  let D : ∀ U : Scheme.{0}, (Γ(U, ⊤))ˣ → Sec ((res ℤ (Tz q)).X 0) U :=
    fun U v => Sec.map φ (unitSec v) - (ρz q).app U 0 (kumT q U v)
  have hDres : ∀ (V U : Scheme.{0}) (h : V ⟶ U) (v : (Γ(U, ⊤))ˣ), IsUnit (q : Γ(U, ⊤)) →
      Sec.res h (D U v) = D V (Units.map h.appTop.hom.toMonoidHom v) := by
    intro V U h v hU
    simp only [D]
    rw [res_sub, map_res, unitSec_res, (ρz q).nat, (kumT_spec q).1 V U h v hU]
  let A : ∀ U : Scheme.{0}, (U ⟶ X) → Sec ((res ℤ (Tz q)).X 0) U → Prop :=
    fun U x s => ∃ v : (Γ(U, ⊤))ˣ, v ^ q = Units.map x.appTop.hom.toMonoidHom u ∧ s = D U v
  have hA : ∀ (V U : Scheme.{0}) (h : V ⟶ U) (x : U ⟶ X) (s : Sec ((res ℤ (Tz q)).X 0) U), A U x s → A V (h ≫ x) (Sec.res h s) := by
    rintro V U h x s ⟨v, hv, rfl⟩
    exact ⟨Units.map h.appTop.hom.toMonoidHom v, by rw [← map_pow, hv, units_map_comp], hDres V U h v (isUnit_q_res x hq)⟩
  have hu : ∀ (U : Scheme.{0}) (x : U ⟶ X) (s t : Sec ((res ℤ (Tz q)).X 0) U), A U x s → A U x t → s = t := by
    rintro U x s t ⟨v, hv, rfl⟩ ⟨v', hv', rfl⟩
    have h := D_inv q κ h2 φ hφ U (isUnit_q_res x hq) v (v' * v⁻¹) (by rw [mul_pow, hv', inv_pow, hv, mul_inv_cancel])
    rw [show v' * v⁻¹ * v = v' by group] at h
    exact h.symm
  have hl : ∀ (U : Scheme.{0}) (x : U ⟶ X), Loc U fun V g => ∃ s, A V (g ≫ x) s := by
    intro U x
    exact loc_mono (roots_loc q h4 U (isUnit_q_res x hq) (Units.map x.appTop.hom.toMonoidHom u))
      (fun V g ⟨v, hv⟩ => ⟨D V v, v, by rw [hv, units_map_comp], rfl⟩)
  obtain ⟨e, hen, heA⟩ := glue_sections ((res ℤ (Tz q)).X 0) X A hA hu hl
  refine ⟨e, hen, fun U x => ?_⟩
  apply sec_eq_of_loc
  refine loc_mono (roots_loc q h4 U (isUnit_q_res x hq) (Units.map x.appTop.hom.toMonoidHom u)) (fun V h ⟨v, hv⟩ => ?_)
  have hv' : v ^ q = Units.map (h ≫ x).appTop.hom.toMonoidHom u := by rw [hv, units_map_comp]
  have k1 : Sec.map ((res ℤ (Tz q)).d 0 1) (Sec.map φ (unitSec v)) = Sec.res (h ≫ x) (Sec.map ψ c) := by
    change Sec.map (φ ≫ (res ℤ (Tz q)).d 0 1) (unitSec v) = _
    rw [← hψ, map_res]
    change Sec.map ψ (Sec.map (cokernel.π κ) (unitSec v)) = _
    rw [pi_unitSec κ h0 h5 u c hq hc (h ≫ x) v hv']
  rw [map_res, hen, heA V (h ≫ x) (D V v) ⟨v, hv', rfl⟩, res_sub, res_comp, hgn, hgk V (h ≫ x) v hv']
  simp only [D]
  rw [map_sub', k1]
end GlobalTheory.EtC.KumUnit
