-- Prove2me | solution 1 for GlobalTheory.LatVecPair.isLattice_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T02:13:24.776746+00:00
-- url     : https://prove2.me/submissions/66930269-35e4-4bee-a383-b2c55dfa9362

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_d0.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LatticeNonzeroVectorPairNormalForms
import Theorems.hex_3f.hex_c7.Thm_GlobalTheory_LatVecPair_mem_inv_coe_iff
import Theorems.hex_7e.hex_a0.Thm_GlobalTheory_LatVecPair_consZero_apply
import Theorems.hex_5b.hex_b8.Thm_GlobalTheory_LatVecPair_cons_eq
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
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
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.LatVecPair
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.LatVecPair
theorem _root_.solution {k : ℕ} (𝔞 : Ideal (𝓞 E)) (L : Submodule (𝓞 E) (Fin k → E))
    (Λ : Submodule (𝓞 E) (Fin (k + 1) → E))
    (h : ∀ y, y ∈ Λ ↔ (∀ t ∈ 𝔞, (t : E) * y 0 ∈ (algebraMap (𝓞 E) E).range) ∧ Fin.tail y ∈ L)
    (ha : 𝔞 ≠ ⊥) (hL : Submodule.IsLattice E L) : Submodule.IsLattice E Λ ∧ Pi.single 0 1 ∈ Λ := by
  have hzero : ∀ z ∈ L, consZero k z ∈ Λ := fun z hz =>
    (h _).mpr ⟨fun t _ => RingHom.mem_range.mpr ⟨0, by simp [consZero_apply]⟩,
      by simpa [consZero_apply] using hz⟩
  have htail0 : ∀ c : E, Fin.tail (Pi.single (0 : Fin (k + 1)) c : Fin (k + 1) → E) = 0 := fun c =>
    funext fun j => by
      show (Pi.single (0 : Fin (k + 1)) c : Fin (k + 1) → E) j.succ = 0
      exact Pi.single_eq_of_ne (Fin.succ_ne_zero j) c
  have h1 : (Pi.single 0 1 : Fin (k + 1) → E) ∈ Λ :=
    (h _).mpr ⟨fun t _ => RingHom.mem_range.mpr ⟨t, by rw [Pi.single_eq_same, mul_one]⟩,
      by rw [htail0]; exact L.zero_mem⟩
  refine ⟨⟨?_, ?_⟩, h1⟩
  · let C : Submodule (𝓞 E) E :=
      (((𝔞 : FractionalIdeal (𝓞 E)⁰ E))⁻¹ : FractionalIdeal (𝓞 E)⁰ E)
    have hCfg : C.FG := FractionalIdeal.fg_of_isUnit _
      (isUnit_iff_ne_zero.mpr (inv_ne_zero (FractionalIdeal.coeIdeal_ne_zero.mpr ha)))
    let φ : (E × (Fin k → E)) →ₗ[𝓞 E] (Fin (k + 1) → E) :=
      ((LinearMap.single E (fun _ : Fin (k + 1) => E) 0).coprod (consZero k)).restrictScalars (𝓞 E)
    have hΛeq : Λ = (C.prod L).map φ := by
      ext y
      constructor
      · intro hy
        obtain ⟨hy0, hyt⟩ := (h y).mp hy
        refine ⟨(y 0, Fin.tail y), ⟨(mem_inv_coe_iff ha _).mpr hy0, hyt⟩, ?_⟩
        show Pi.single 0 (y 0) + consZero k (Fin.tail y) = y
        rw [← cons_eq, Fin.cons_self_tail]
      · rintro ⟨⟨c, z⟩, ⟨hc, hz⟩, rfl⟩
        show Pi.single 0 c + consZero k z ∈ Λ
        rw [← cons_eq]
        exact (h _).mpr ⟨by simpa using (mem_inv_coe_iff ha c).mp hc, by simpa using hz⟩
    rw [hΛeq]
    exact (hCfg.prod hL.fg).map φ
  · rw [eq_top_iff]
    intro y _
    rw [← Fin.cons_self_tail y, cons_eq]
    refine Submodule.add_mem _ ?_ ?_
    · have hs : (Pi.single 0 (y 0) : Fin (k + 1) → E) = y 0 • Pi.single 0 1 := by
        ext j
        by_cases hj : j = 0
        · subst hj
          simp
        · simp [Pi.single_eq_of_ne hj]
      rw [hs]
      exact Submodule.smul_mem _ _ (Submodule.subset_span h1)
    · have hy : Fin.tail y ∈ Submodule.span E (L : Set (Fin k → E)) := by
        rw [hL.span_eq_top]
        trivial
      have hmap : (Submodule.span E (L : Set (Fin k → E))).map (consZero k) ≤
          Submodule.span E (Λ : Set (Fin (k + 1) → E)) := by
        rw [Submodule.map_span_le]
        intro z hz
        exact Submodule.subset_span (hzero z hz)
      exact hmap ⟨_, hy, rfl⟩
end GlobalTheory.LatVecPair
