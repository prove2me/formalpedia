-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ForSecondHalf_FibreDim_proof_6e087b4fa6ad
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T18:09:01.988731+00:00
-- url     : https://prove2.me/submissions/f78dd63c-2f99-441f-aa8b-ffc6c8d3b339

import Mathlib
import Definitions.hex_3b.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MixedFieldContraction_ContractMixedFieldStatement
import Definitions.hex_2a.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PIntDomainDim
import Definitions.hex_25.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PEvalKerKrullDim
import Definitions.hex_40.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PFibreMultiHomog
import Definitions.hex_80.hex_67.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_FibreDim
import Theorems.hex_d0.hex_34.Thm_P2M_GroundTheory_Heights__Heights_ForSecondHalf_FibreTranscendenceDegree_trdeg_eq_of_forall_div_6a81eaa8e040
import Theorems.hex_c2.hex_65.Thm_P2M_GroundTheory_Heights__Heights_ForSecondHalf_FibreTranscendenceDegree_trdeg_quot_ker_49a962a5ab3c
import Theorems.hex_60.hex_32.Thm_P2M_GroundTheory_Heights__Heights_ForSecondHalf_FibreTranscendenceDegree_trdeg_of_isArithVar_582e8661df64
import Theorems.hex_dc.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_ForSecondHalf_FibreTranscendenceDegree_aeval_mem_closure_0de02a98dc7e
import Theorems.hex_dd.hex_36.Thm_P2M_GroundTheory_Heights__Heights_ConeTrdeg_proof_69ca55d428ae
import Theorems.hex_82.hex_08.Thm_P2M_GroundTheory_Heights__Heights_CoordConeArithVar_proof_c88814975c4f
import Theorems.hex_9f.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PFContracted_key_d10b44fcabab
import Theorems.hex_70.hex_9b.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PFContracted_proof_c7e248874611
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_61.hex_40.Thm_P2M_GroundTheory_Heights__Heights_IntDomainDim_proof_5fd7126bc8a9
import Theorems.hex_9f.hex_43.Thm_P2M_GroundTheory_Heights__Heights_Inter_ArithmeticIntersectionFibreMultiHomogeneous_proof_7a2ef7a4ee08
import Theorems.hex_e7.hex_43.Thm_P2M_GroundTheory_Heights__Heights_Inter_EvalKerKrullDim_proof_01f434838968
import Theorems.hex_e9.hex_87.Thm_P2M_GroundTheory_Heights__Heights_Inter_GenericPointExists_proof_ea6d93ea06df
import Theorems.hex_9e.hex_f1.Thm_P2M_GroundTheory_Heights__Heights_Inter_ProjectivePointVertical_proof_a79ac426f0e0
import Theorems.hex_f3.hex_96.Thm_P2M_GroundTheory_Heights__Heights_Inter_PushforwardProjectivePoint_proof_8635eeb8fcd1
import Theorems.hex_db.hex_2c.Thm_P2M_GroundTheory_Heights__Heights_Targets_FibreMultiHomog_proof_211e61af11a8
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ForSecondHalf
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
open FibreTranscendenceDegree
namespace GroundTheory.Heights₂.Heights.ForSecondHalf
namespace FibreDim
theorem _root_.solution : FibreDimStatement := by
  intro K _ ι _ K' _ ι' _ κ v P' d r G hv hP' hP
  classical
  refine ⟨⟨RingHom.ker_isPrime _, Targets.FibreMultiHomog.proof K ι K' ι' κ v P' G hv hP'.2.1.2.1,
    fun k => ?_⟩, ?_⟩
  · obtain ⟨i, hi⟩ := hP'.2.1.2.2 k.1
    refine ⟨i, fun h => hi ?_⟩
    rw [fibreIdeal, RingHom.mem_ker, aeval_X] at h
    rw [← G.genericFibre_ker_target, RingHom.mem_ker, aeval_X]
    exact h
  rw [fibreIdeal, Inter.EvalKerKrullDim.proof (FibreBlock κ) (fibreIdx ι' κ) G.Φ G.Φ']
  set E := IntermediateField.adjoin G.Φ
    (Set.range fun q : (Σ k : FibreBlock κ, ι' k.1) => G.x' ⟨q.1.1, q.2⟩) with hEdef

  have hZ : Function.Injective (algebraMap ℤ G.Φ) := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    have hmem : (C a : MRing ι) ∈ imageZ v P' := by
      rw [← G.ker_x, RingHom.mem_ker, aeval_C]
      exact ha
    have h' : a ∈ (imageZ v P').comap (C : ℤ →+* MRing ι) := hmem
    rw [show (imageZ v P').comap (C : ℤ →+* MRing ι) = ⊥ from hP.2.2.1] at h'
    exact (Submodule.mem_bot ℤ).mp h'

  obtain ⟨t, ht, htd⟩ := trdeg_of_isArithVar hP
  have hΦ : Algebra.trdeg ℤ G.Φ = t := by
    rw [trdeg_eq_of_forall_div (aeval G.x : MRing ι →ₐ[ℤ] G.Φ).range hZ, ← trdeg_quot_ker, G.ker_x, ht]
    intro c
    obtain ⟨f, g, hg, rfl⟩ := G.gen c
    exact ⟨_, _, ⟨f, rfl⟩, ⟨g, rfl⟩, hg, rfl⟩

  have hxE : ∀ q, G.x' q ∈ E := by
    intro q
    by_cases hq : q.1 ∈ Set.range κ
    · obtain ⟨p, rfl⟩ := hv.2.2.2 q hq
      rw [G.compat]
      exact E.algebraMap_mem _
    · exact IntermediateField.subset_adjoin _ _ ⟨⟨⟨q.1, hq⟩, q.2⟩, rfl⟩
  set xE : (Σ k', ι' k') → E := fun q => ⟨G.x' q, hxE q⟩ with hxEdef
  have hval : ∀ f : MRing ι', ((aeval xE f : E) : G.Φ') = aeval G.x' f := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C a => simp
    | add f g hf hg => simp only [map_add, IntermediateField.coe_add, hf, hg]
    | mul_X f i hf =>
      simp only [map_mul, IntermediateField.coe_mul, hf, aeval_X]
      rfl
  have hkerE : RingHom.ker (aeval xE : MRing ι' →ₐ[ℤ] E) = P' := by
    ext f
    rw [RingHom.mem_ker]
    constructor
    · intro h
      have h2 : f ∈ RingHom.ker (aeval G.x' : MRing ι' →ₐ[ℤ] G.Φ') := by
        rw [RingHom.mem_ker, ← hval f, h]
        rfl
      rwa [G.genericFibre_ker_target] at h2
    · intro h
      have h2 := h
      rw [← G.genericFibre_ker_target, RingHom.mem_ker, ← hval f] at h2
      exact Subtype.ext h2

  obtain ⟨t', ht', htd'⟩ := trdeg_of_isArithVar hP'
  have hZE : Function.Injective (algebraMap ℤ E) := by
    intro a b hab
    apply hZ
    apply (algebraMap G.Φ E).injective
    simpa using hab
  have hE : Algebra.trdeg ℤ E = t' := by
    rw [trdeg_eq_of_forall_div (aeval xE : MRing ι' →ₐ[ℤ] E).range hZE, ← trdeg_quot_ker, hkerE, ht']
    intro e

    have hle : E.toSubfield ≤ Subfield.closure (Set.range G.x') := by
      rw [hEdef, IntermediateField.adjoin_toSubfield]
      refine Subfield.closure_le.2 (Set.union_subset ?_ ?_)
      · rintro _ ⟨c, rfl⟩
        obtain ⟨f, g, -, rfl⟩ := G.gen c
        have key : ∀ f : MRing ι, algebraMap G.Φ G.Φ' (aeval G.x f) = aeval G.x' (rename v f) := by
          intro f
          induction f using MvPolynomial.induction_on with
          | C a => simp
          | add f g hf hg => simp only [map_add, hf, hg]
          | mul_X f i hf => simp only [map_mul, hf, aeval_X, rename_X, G.compat]
        rw [map_div₀, key, key]
        exact div_mem (aeval_mem_closure _ _) (aeval_mem_closure _ _)
      · rintro _ ⟨q, rfl⟩
        exact Subfield.subset_closure ⟨_, rfl⟩
    obtain ⟨a, ha, b, hb, hab⟩ := Subfield.mem_closure_iff.mp (hle e.2)
    have hsub : Subring.closure (Set.range G.x') ≤ (aeval G.x' : MRing ι' →ₐ[ℤ] G.Φ').range.toSubring := by
      rw [Subring.closure_le]
      rintro _ ⟨q, rfl⟩
      exact ⟨X q, aeval_X _ _⟩
    obtain ⟨f, rfl⟩ := hsub ha
    obtain ⟨g, rfl⟩ := hsub hb
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hab
    by_cases hg : aeval xE g = 0
    · refine ⟨0, 1, zero_mem _, one_mem _, one_ne_zero, ?_⟩
      have hg' : (aeval G.x' g : G.Φ') = 0 := by rw [← hval, hg]; rfl
      apply Subtype.ext
      rw [← hab, hg', div_zero]
      simp
    · refine ⟨aeval xE f, aeval xE g, ⟨f, rfl⟩, ⟨g, rfl⟩, hg, ?_⟩
      apply Subtype.ext
      rw [IntermediateField.coe_div, hval, hval]
      exact hab.symm

  have : FaithfulSMul ℤ G.Φ := (faithfulSMul_iff_algebraMap_injective ℤ G.Φ).mpr hZ
  have : FaithfulSMul G.Φ E := (faithfulSMul_iff_algebraMap_injective G.Φ E).mpr (algebraMap G.Φ E).injective
  have hadd := trdeg_add_eq ℤ G.Φ (A := E)
  rw [hΦ, hE] at hadd
  have hc : Fintype.card (FibreBlock κ) + Fintype.card K = Fintype.card K' := by
    simp only [← Nat.card_eq_fintype_card]
    have h1 := Set.ncard_add_ncard_compl (Set.range κ)
    rw [Set.ncard_range_of_injective hv.1, add_comm] at h1
    exact h1
  have hlt : Algebra.trdeg G.Φ E < Cardinal.aleph0 :=
    lt_of_le_of_lt (le_add_self.trans_eq hadd) Cardinal.natCast_lt_aleph0
  obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.1 hlt
  rw [hm] at hadd
  have hm' : t + m = t' := by exact_mod_cast hadd
  have hmr : m = r + Fintype.card (FibreBlock κ) := by omega
  rw [hm, hmr, Cardinal.toENat_nat]
  rfl
end FibreDim
end GroundTheory.Heights₂.Heights.ForSecondHalf
