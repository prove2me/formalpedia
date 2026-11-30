-- Prove2me | solution 1 for GlobalTheory.St.G.Inter.exists_retraction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T16:05:50.712974+00:00
-- url     : https://prove2.me/submissions/5a303230-0825-47e9-baad-9e4ffc662082

import Mathlib
import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SelfDualAt
import Definitions.hex_b8.hex_3f.Def_Formalism_LocalToGlobal_HermitianForms_TiedStep
import Definitions.hex_46.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MulVecMemLatS
import Theorems.hex_ef.hex_32.Thm_GlobalTheory_St_G_Inter_exists_smul_mem
import Theorems.hex_52.hex_74.Thm_GlobalTheory_St_G_Inter_exists_extend
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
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
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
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


section
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms NumberField IsDedekindDomain Matrix GlobalTheory.St.G
open scoped TensorProduct
namespace GlobalTheory.St.G.Inter
section General
variable {O K : Type} [CommRing O] [IsDomain O] [Field K] [Algebra O K] [IsFractionRing O K]
private theorem retract_lemma_3 [IsDedekindDomain O] {M : Type} [AddCommGroup M] [Module O M] [Module.Finite O M]
    (ψ : M →ₗ[O] K) : ∃ r : M →ₗ[O] M, (∀ x, ψ (r x) = 0) ∧ ∀ x, ψ x = 0 → r x = x := by
  by_cases h0 : ∀ x, ψ x = 0
  · exact ⟨LinearMap.id, fun x => h0 x, fun x _ => rfl⟩
  simp only [not_forall] at h0
  obtain ⟨x₀, hx₀⟩ := h0
  have hfg : (LinearMap.range ψ).FG := by
    rw [LinearMap.range_eq_map]
    exact (Module.Finite.fg_top).map ψ
  let J : FractionalIdeal (nonZeroDivisors O) K :=
    ⟨LinearMap.range ψ, FractionalIdeal.isFractional_of_fg (S := nonZeroDivisors O) hfg⟩
  have hJc : ∀ y, y ∈ J ↔ y ∈ LinearMap.range ψ := fun y => Iff.rfl
  have hJ : J ≠ 0 := by
    intro hJ
    have h := (hJc (ψ x₀)).2 (LinearMap.mem_range_self ψ x₀)
    rw [hJ, FractionalIdeal.mem_zero_iff] at h
    exact hx₀ h
  have hint : ∀ b ∈ J⁻¹, ∀ x, ∃ o : O, algebraMap O K o = b * ψ x := fun b hb x =>
    (FractionalIdeal.mem_one_iff (S := nonZeroDivisors O)).1
      (((FractionalIdeal.mem_inv_iff hJ).1 hb) (ψ x) ((hJc _).2 (LinearMap.mem_range_self ψ x)))
  have h1 : (1 : K) ∈ (J : Submodule O K) * ((J⁻¹ : FractionalIdeal (nonZeroDivisors O) K) : Submodule O K) := by
    rw [← FractionalIdeal.coe_mul, mul_inv_cancel₀ hJ, FractionalIdeal.mem_coe]
    exact FractionalIdeal.one_mem_one (S := nonZeroDivisors O)
  obtain ⟨g, hg1, hg2⟩ : ∃ g : M →ₗ[O] M, (∀ x, ψ (g x) = 1 * ψ x) ∧ ∀ x, ψ x = 0 → g x = 0 := by
    refine Submodule.mul_induction_on
      (C := fun y => ∃ g : M →ₗ[O] M, (∀ x, ψ (g x) = y * ψ x) ∧ ∀ x, ψ x = 0 → g x = 0) h1 ?_ ?_
    · intro a ha b hb
      obtain ⟨l, rfl⟩ := LinearMap.mem_range.1 ((hJc a).1 (FractionalIdeal.mem_coe.1 ha))
      have hb' := hint b (FractionalIdeal.mem_coe.1 hb)
      let c : M →ₗ[O] O :=
        { toFun := fun x => (hb' x).choose
          map_add' := fun x y => by
            apply IsFractionRing.injective O K
            rw [(hb' (x + y)).choose_spec, map_add (algebraMap O K), (hb' x).choose_spec,
              (hb' y).choose_spec, map_add ψ, mul_add]
          map_smul' := fun o x => by
            apply IsFractionRing.injective O K
            rw [(hb' (o • x)).choose_spec, RingHom.id_apply, smul_eq_mul, map_mul,
              (hb' x).choose_spec, map_smul ψ, Algebra.smul_def]
            ring }
      have hc : ∀ x, algebraMap O K (c x) = b * ψ x := fun x => (hb' x).choose_spec
      refine ⟨c.smulRight l, fun x => ?_, fun x hx => ?_⟩
      · rw [LinearMap.smulRight_apply, map_smul ψ, Algebra.smul_def, hc]
        ring
      · have hcx : c x = 0 := IsFractionRing.injective O K (by rw [hc, hx, mul_zero, map_zero])
        rw [LinearMap.smulRight_apply, hcx, zero_smul]
    · rintro y z ⟨g, hg1, hg2⟩ ⟨g', hg1', hg2'⟩
      refine ⟨g + g', fun x => ?_, fun x hx => ?_⟩
      · rw [LinearMap.add_apply, map_add, hg1, hg1', add_mul]
      · rw [LinearMap.add_apply, hg2 x hx, hg2' x hx, add_zero]
  refine ⟨LinearMap.id - g, fun x => ?_, fun x hx => ?_⟩
  · rw [LinearMap.sub_apply, map_sub, hg1, one_mul, LinearMap.id_apply, sub_self]
  · rw [LinearMap.sub_apply, hg2 x hx, LinearMap.id_apply, sub_zero]
end General
section Retr
variable {O K : Type} [CommRing O] [IsDedekindDomain O] [Field K] [Algebra O K] [IsFractionRing O K]
end Retr
end GlobalTheory.St.G.Inter
end

set_option autoImplicit false
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms NumberField IsDedekindDomain Matrix GlobalTheory.St.G
open scoped TensorProduct
open GlobalTheory GlobalTheory.St GlobalTheory.St.G GlobalTheory.St.G.Inter
variable {O K : Type} [CommRing O] [IsDedekindDomain O] [Field K] [Algebra O K] [IsFractionRing O K]
namespace GlobalTheory.St.G.Inter
theorem _root_.solution {U V : Type} [AddCommGroup U] [Module K U] [Module O U] [IsScalarTower O K U]
    [AddCommGroup V] [Module K V] [Module O V] [IsScalarTower O K V]
    (q : U →ₗ[K] V) (hq : Function.Injective q) (L : Submodule O V) [Module.Finite O L]
    (hL : Submodule.span K (L : Set V) = ⊤) :
    ∃ T : V →ₗ[K] U, (∀ u, T (q u) = u) ∧ ∀ x ∈ L, q (T x) ∈ L := by
  classical
  have : Module.Finite K V := by
    obtain ⟨S, hS⟩ := Module.Finite.iff_fg.1 ‹Module.Finite O L›
    refine ⟨⟨S, ?_⟩⟩
    rw [← Submodule.span_span_of_tower O K, hS, hL]
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.range q)
  let pC : V →ₗ[K] C := Submodule.projectionOnto C (LinearMap.range q) hC.symm
  let b := Module.finBasis K C
  let φ : Fin (Module.finrank K C) → V →ₗ[K] K := fun i => b.coord i ∘ₗ pC
  have hW : ∀ v : V, v ∈ LinearMap.range q ↔ ∀ i, φ i v = 0 := fun v => by
    rw [← Submodule.projectionOnto_apply_eq_zero_iff hC.symm, ← b.forall_coord_eq_zero_iff]
    exact Iff.rfl
  have key : ∀ s : Finset (Fin (Module.finrank K C)), ∃ r : L →ₗ[O] L,
      (∀ x, ∀ i ∈ s, φ i (r x : V) = 0) ∧ ∀ x : L, (∀ i ∈ s, φ i (x : V) = 0) → r x = x := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · exact ⟨LinearMap.id, fun x i hi => by simp at hi, fun x _ => rfl⟩
    · intro j s _ ih
      obtain ⟨r, hr1, hr2⟩ := ih
      obtain ⟨r', hr'1, hr'2⟩ := retract_lemma_3 ((((φ j).restrictScalars O) ∘ₗ L.subtype) ∘ₗ r)
      refine ⟨r ∘ₗ r' ∘ₗ r, fun x i hi => ?_, fun x hx => ?_⟩
      · rcases Finset.mem_insert.1 hi with rfl | hi
        · simpa using hr'1 (r x)
        · simpa using hr1 (r' (r x)) i hi
      · have hrx : r x = x := hr2 x fun i hi => hx i (Finset.mem_insert_of_mem hi)
        have hr'x : r' x = x := hr'2 x (by simpa [hrx] using hx j (Finset.mem_insert_self j s))
        simp only [LinearMap.comp_apply, hrx, hr'x]
  obtain ⟨r, hr1, hr2⟩ := key Finset.univ
  have hrW : ∀ x, (r x : V) ∈ LinearMap.range q := fun x =>
    (hW _).2 fun i => hr1 x i (Finset.mem_univ i)
  have hrfix : ∀ x : L, (x : V) ∈ LinearMap.range q → r x = x := fun x hx =>
    hr2 x fun i _ => (hW _).1 hx i
  have hex : ∀ x : L, ∃ u, q u = (r x : V) := fun x => LinearMap.mem_range.1 (hrW x)
  let t : L →ₗ[O] U :=
    { toFun := fun x => (hex x).choose
      map_add' := fun x y => by
        apply hq
        rw [(hex (x + y)).choose_spec, map_add q, (hex x).choose_spec, (hex y).choose_spec,
          map_add r, Submodule.coe_add]
      map_smul' := fun o x => by
        apply hq
        rw [(hex (o • x)).choose_spec, RingHom.id_apply, LinearMap.map_smul_of_tower q,
          (hex x).choose_spec, map_smul r, Submodule.coe_smul] }
  have ht : ∀ x, q (t x) = (r x : V) := fun x => (hex x).choose_spec
  obtain ⟨T, hT⟩ := exists_extend L hL t
  refine ⟨T, fun u => ?_, fun x hx => ?_⟩
  · obtain ⟨a, ha⟩ := exists_smul_mem L hL (q u)
    have hmem : ((⟨(a : O) • q u, ha⟩ : L) : V) ∈ LinearMap.range q :=
      LinearMap.mem_range.2 ⟨(a : O) • u, LinearMap.map_smul_of_tower q _ u⟩
    have h1 : t ⟨(a : O) • q u, ha⟩ = (a : O) • u := by
      apply hq
      rw [ht, hrfix _ hmem, LinearMap.map_smul_of_tower]
    have h2 : (a : O) • T (q u) = (a : O) • u := by
      rw [← LinearMap.map_smul_of_tower, ← h1]
      exact hT ⟨(a : O) • q u, ha⟩
    have hne : algebraMap O K a ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors a.2
    rw [← algebraMap_smul K (a : O), ← algebraMap_smul K (a : O) u] at h2
    exact smul_right_injective U hne h2
  · rw [show T x = t ⟨x, hx⟩ from hT ⟨x, hx⟩, ht]
    exact (r ⟨x, hx⟩).2
end GlobalTheory.St.G.Inter
