-- Prove2me | solution 1 for GlobalTheory.GaloisTwist.isSDLat_twist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T01:37:23.48117+00:00
-- url     : https://prove2.me/submissions/b913d28f-e41d-4d8d-a014-bde2f210ce81

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_cb.hex_38.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_Principal
import Definitions.hex_7c.hex_f9.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_InertiaGaloisSymmetry_KcDiffSmulMem
import Definitions.hex_1a.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsSelfDualPairGaloisConjugateHomLattice
import Theorems.hex_38.hex_8e.Thm_GlobalTheory_GaloisTwist_map_mem_range
import Theorems.hex_dc.hex_ef.Thm_GlobalTheory_GaloisTwist_smul_mem_twist
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_b0.hex_da.Thm_Formalism_FrobeniusOrbits_Principal_sum_comm
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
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
attribute [local simp] Formalism.H.dualEquiv_apply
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
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators Pointwise nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.GaloisTwist
variable {E : Type} [Field E] [NumberField E]
variable [StarRing E]
namespace GlobalTheory.GaloisTwist
theorem _root_.solution (σ : E ≃ₐ[ℚ] E) (hs : ∀ x, σ (star x) = star (σ x)) {C : Set E}
    (h1 : ∀ c ∈ C, ∀ d ∈ C, star c * d ∈ (algebraMap (𝓞 E) E).range)
    {ι : Type} [Fintype ι] {c d : ι → E} (hc : ∀ i, c i ∈ C) (hd : ∀ i, d i ∈ C)
    (h2 : ∑ i, star (c i) * d i = 1) {N : ℕ} {L : Submodule (𝓞 E) (Fin N → E)}
    (hL : IsSDLat E N L) : IsSDLat E N (twist σ C L) := by
  have hdec : ∀ v : Fin N → E,
      v = ∑ i, d i • (σ ∘ (σ.symm ∘ (star (c i) • v) : Fin N → E) : Fin N → E) := by
    intro v
    funext k
    simp only [Finset.sum_apply, Pi.smul_apply, Function.comp, AlgEquiv.apply_symm_apply, smul_eq_mul]
    conv_lhs => rw [← one_mul (v k), ← h2, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hH : ∀ (a : E) (u y : Fin N → E), stdH E N (a • (σ ∘ u : Fin N → E)) y =
      σ (stdH E N u (σ.symm ∘ (star a • y))) := by
    intro a u y
    simp only [stdH, map_sum, map_mul, hs, Function.comp, Pi.smul_apply, smul_eq_mul,
      AlgEquiv.apply_symm_apply, star_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  obtain ⟨⟨s, hs'⟩, hspan, hdual⟩ := hL
  refine ⟨?_, ?_, fun y => ⟨fun hy x hx => ?_, fun hy a ha => ?_⟩⟩
  · have hfin : (⋃ i, (fun u : Fin N → E => d i • (σ ∘ u : Fin N → E)) '' (s : Set (Fin N → E))).Finite :=
      Set.finite_iUnion fun i => s.finite_toSet.image _
    refine Submodule.FG.of_le (Submodule.fg_span hfin) fun v hv => ?_
    rw [hdec v]
    refine Submodule.sum_mem _ fun i _ => ?_
    have hu := hv (c i) (hc i)
    generalize (σ.symm ∘ (star (c i) • v) : Fin N → E) = u at hu
    rw [← hs'] at hu
    induction hu using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span (Set.mem_iUnion.2 ⟨i, x, hx, rfl⟩)
    | zero =>
      convert Submodule.zero_mem _ using 1
      funext k; simp
    | add x y _ _ hx hy =>
      convert Submodule.add_mem _ hx hy using 1
      funext k; simp [mul_add]
    | smul r x _ hx =>
      rw [comp_int_smul, smul_comm]
      exact Submodule.smul_mem _ _ hx
  · have key : ∀ u ∈ Submodule.span E (L : Set (Fin N → E)),
        (σ ∘ u : Fin N → E) ∈ Submodule.span E (twist σ C L : Set (Fin N → E)) := by
      intro u hu
      induction hu using Submodule.span_induction with
      | mem x hx =>
        have : (σ ∘ x : Fin N → E) = ∑ i, star (c i) • d i • (σ ∘ x : Fin N → E) := by
          simp only [smul_smul]
          rw [← Finset.sum_smul, h2, one_smul]
        rw [this]
        exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
          (Submodule.subset_span (smul_mem_twist σ h1 (hd i) hx))
      | zero =>
        convert Submodule.zero_mem _ using 1
        funext k; simp
      | add x y _ _ hx hy =>
        convert Submodule.add_mem _ hx hy using 1
        funext k; simp
      | smul r x _ hx =>
        convert Submodule.smul_mem _ (σ r) hx using 1
        funext k; simp
    rw [eq_top_iff]
    intro v _
    have := key (σ.symm ∘ v) (hspan ▸ Submodule.mem_top)
    convert this using 1
    funext k; simp
  · have hsum : stdH E N x y = ∑ i, stdH E N
        (d i • (σ ∘ (σ.symm ∘ (star (c i) • x) : Fin N → E) : Fin N → E)) y := by
      conv_lhs => rw [hdec x]
      simp only [stdH, Finset.sum_apply, star_sum, Finset.sum_mul]
      exact Finset.sum_comm
    rw [hsum]
    refine sum_mem fun i _ => ?_
    rw [hH]
    exact map_mem_range σ ((hdual _).1 (hy _ (hd i)) _ (hx _ (hc i)))
  · refine (hdual _).2 fun u hu => ?_
    have := map_mem_range σ.symm (hy _ (smul_mem_twist σ h1 ha hu))
    rwa [hH, AlgEquiv.symm_apply_apply] at this
end GlobalTheory.GaloisTwist
