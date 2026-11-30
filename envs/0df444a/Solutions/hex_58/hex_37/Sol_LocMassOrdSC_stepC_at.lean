-- Prove2me | solution 1 for LocMassOrdSC.stepC_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:27:12.328388+00:00
-- url     : https://prove2.me/submissions/dfbad3e7-bbf7-4e34-b271-2b0ddd3ae16a

import Definitions.hex_3f.hex_75.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassOrder_ContinuousHRRight
import Definitions.hex_f6.hex_98.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassOrder_MeasurableConjugateCompact
import Theorems.hex_f5.hex_fa.Thm_LocMassOrdSC_kvc_mul
import Theorems.hex_f7.hex_95.Thm_LocMassOrdSC_kvc_inv
import Theorems.hex_a6.hex_cd.Thm_LocMassOrdSC_uo_of_mem
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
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
noncomputable section
open LocMassOrdSC
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.LocVol MeasureTheory
  NumberField IsDedekindDomain LocMassOrdW
open scoped TensorProduct Classical
namespace LocMassOrdSC
theorem _root_.solution {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (ψ : AddChar (AF F) ℂ)
    (v : HeightOneSpectrum (𝓞 F)) {r : ℕ} (P : Frame E n r) (Λ : Set (Fin n → E))
    (μG : Measure (HA (Fv F v) σ J)) (μS : Measure (Ssub (Fv F v) σ J P))
    (μS0 : Measure (S0 (Fv F v) σ J P)) (y : HA (Fv F v) σ J)
    (h : FrameHyp σ J ψ v P Λ μG μS μS0 y)
    (hC0 : MeasurableSet {g : HA (Fv F v) σ J | y * g * y⁻¹ ∈ Formalism.L2.SG.TypedSets.Kv σ J Λ v})
    (hU0 : MeasurableSet (UO (E := E) v r))
    (hE0 : ∀ x : UIdx r → Fv F v ⊗[F] E, ∃ g : HA (Fv F v) σ J,
      ∀ b, lin (Fv F v) σ J g (ratV (F := F) (Fv F v) (F0 P b)) =
        ∑ a, uMat v x a b • ratV (F := F) (Fv F v) (F0 P a))
    (hK0 : ∀ x ∈ UO (E := E) v r, ∃ g : HA (Fv F v) σ J,
      (∀ b, lin (Fv F v) σ J g (ratV (F := F) (Fv F v) (F0 P b)) =
        ∑ a, uMat v x a b • ratV (F := F) (Fv F v) (F0 P a)) ∧
      y * g * y⁻¹ ∈ Formalism.L2.SG.TypedSets.Kv σ J Λ v) :
    μS (KSvT σ J v P Λ y) = μS0 (stabilizerConjugateCompact σ J v P Λ y) * sdE (E := E) ψ v (UIdx r) (UO v r) := by
  obtain ⟨_, _, _, _, _, _, _, _, hpu, hy⟩ := id h
  have hC := hC0
  set C := {g : HA (Fv F v) σ J | y * g * y⁻¹ ∈ Formalism.L2.SG.TypedSets.Kv σ J Λ v} with hCdef
  let t : (UIdx r → Fv F v ⊗[F] E) → HA (Fv F v) σ J := fun x =>
    if hx : x ∈ UO (E := E) v r then (hK0 x hx).choose
    else (hE0 x).choose
  have ht : ∀ x b, lin (Fv F v) σ J (t x) (ratV (F := F) (Fv F v) (F0 P b)) =
      ∑ a, uMat v x a b • ratV (F := F) (Fv F v) (F0 P a) := by
    intro x b
    by_cases hx : x ∈ UO (E := E) v r
    · simp only [t, dif_pos hx]
      exact (hK0 x hx).choose_spec.1 b
    · simp only [t, dif_neg hx]
      exact (hE0 x).choose_spec b
  have htK : ∀ x ∈ UO (E := E) v r, y * t x * y⁻¹ ∈ Formalism.L2.SG.TypedSets.Kv σ J Λ v := by
    intro x hx
    simp only [t, dif_pos hx]
    exact (hK0 x hx).choose_spec.2
  have hiff : ∀ x (s0 : S0 (Fv F v) σ J P), (s0 : HA (Fv F v) σ J) * t x ∈ C ↔
      x ∈ UO (E := E) v r ∧ s0 ∈ stabilizerConjugateCompact σ J v P Λ y := by
    intro x s0
    constructor
    · intro hk
      have hx := uo_of_mem σ J v P Λ hy s0 (t x) x (ht x) hk
      refine ⟨hx, ?_⟩
      have := kvc_mul σ J v Λ hk (kvc_inv σ J v Λ (htK x hx))
      change y * (s0 : HA (Fv F v) σ J) * y⁻¹ ∈ Formalism.L2.SG.TypedSets.Kv σ J Λ v
      convert this using 1
      group
    · rintro ⟨hx, hs⟩
      have := kvc_mul σ J v Λ hs (htK x hx)
      rw [hCdef, Set.mem_ofPred_eq]
      convert this using 1
      group
  have hL : μS (KSvT σ J v P Λ y) = ∫⁻ g, C.indicator 1 g ∂(amb μS) := by
    rw [lintegral_indicator_one hC, Measure.map_apply measurable_subtype_coe hC]
    rfl
  rw [hL, hpu (C.indicator 1) (measurable_one.indicator hC) t ht]
  have hs0m : MeasurableSet (stabilizerConjugateCompact σ J v P Λ y) := measurable_subtype_coe hC
  have hpt : ∀ x, ∫⁻ s0, C.indicator 1 ((s0 : HA (Fv F v) σ J) * t x) ∂μS0 =
      (UO (E := E) v r).indicator 1 x * μS0 (stabilizerConjugateCompact σ J v P Λ y) := by
    intro x
    have hq : ∀ s0 : S0 (Fv F v) σ J P,
        C.indicator (1 : HA (Fv F v) σ J → ENNReal) ((s0 : HA (Fv F v) σ J) * t x) =
          (UO (E := E) v r).indicator 1 x * (stabilizerConjugateCompact σ J v P Λ y).indicator 1 s0 := by
      intro s0
      by_cases h1 : (s0 : HA (Fv F v) σ J) * t x ∈ C
      · obtain ⟨a1, a2⟩ := (hiff x s0).1 h1
        rw [Set.indicator_of_mem h1, Set.indicator_of_mem a1, Set.indicator_of_mem a2]
        simp
      · rw [Set.indicator_of_notMem h1]
        by_cases a1 : x ∈ UO (E := E) v r
        · have a2 : s0 ∉ stabilizerConjugateCompact σ J v P Λ y := fun a2 => h1 ((hiff x s0).2 ⟨a1, a2⟩)
          rw [Set.indicator_of_notMem a2, mul_zero]
        · rw [Set.indicator_of_notMem a1, zero_mul]
    simp_rw [hq]
    rw [lintegral_const_mul _ (measurable_one.indicator hs0m), lintegral_indicator_one hs0m]
  simp_rw [hpt]
  rw [lintegral_mul_const _ (measurable_one.indicator hU0), lintegral_indicator_one hU0,
    mul_comm]
end LocMassOrdSC
