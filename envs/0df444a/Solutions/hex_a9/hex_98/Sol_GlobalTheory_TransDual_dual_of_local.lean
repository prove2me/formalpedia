-- Prove2me | solution 1 for GlobalTheory.TransDual.dual_of_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T06:51:15.774505+00:00
-- url     : https://prove2.me/submissions/e572de8e-a9c4-45a4-9527-6957de35deea

import Mathlib
import Definitions.hex_63.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSelfDualE
import Definitions.hex_98.hex_3b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_PairingNondegenerateHolds
import Definitions.hex_69.hex_ca.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_FkPderivBlockEmbNe
import Definitions.hex_0a.hex_ee.Def_Formalism_GradedWeylDivisibility_StatementE
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_ba.hex_ac.Def_Formalism_QuotientMetricDivisors_ReductionLemmaZero
import Definitions.hex_89.hex_c1.Def_Formalism_QuotientMetricDivisors_ProdFormula
import Definitions.hex_d4.hex_2a.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LeafBounds_MeanMaxLeaf_LeafMMFree
import Definitions.hex_68.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeHasBasisAtEveryFinitePlace
import Definitions.hex_4a.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DualLatticeIsLatticeAndHermitianDual
import Definitions.hex_dc.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TransportedLatticeLocalizationFreeLeCoefficientSStatement
import Definitions.hex_f2.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StdWeylLatticesFgAndSpanCoeffSpace
import Definitions.hex_17.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StandardWeylLatticesFockDualStatement
import Definitions.hex_88.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TransportedWeylLatticeHermitianDuality
import Theorems.hex_bf.hex_8a.Thm_GlobalTheory_TransDual_mem_of_forall_locP
import Theorems.hex_fd.hex_63.Thm_GlobalTheory_TransDual_mem_localization_of_mem
import Theorems.hex_62.hex_d0.Thm_GlobalTheory_TransDual_mem_localization_dual
import Theorems.hex_e6.hex_c5.Thm_GlobalTheory_TransDual_pair_integral_iff
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a3.hex_29.Thm_Formalism_L2_DIV_pairK_apply
import Theorems.hex_c6.hex_dc.Thm_Formalism_L2_DIV_pairTransport
import Theorems.hex_77.hex_4b.Thm_Formalism_L2_DIV_polyAction_mul
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_70.hex_b0.Thm_GlobalTheory_TransLoc_mem_of_forall_locP
import Theorems.hex_b9.hex_d6.Thm_P2M_Formalism_L2_DIV_polyAction_one__f4d3cf3e4198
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
open NumberField IsDedekindDomain MvPolynomial Formalism.BasicNotions Formalism.L2.DIV Formalism.DivisionValues GlobalTheory.TestLat Formalism.L2.Indef.Tree.ArchimedeanLeafBounds.Cuts
open scoped Matrix ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.TransDual
open Formalism.HermitianLatticesTheory (localization₂)
variable {K : Type} [Field K] [NumberField K] [StarRing K] {ι : Type} [Fintype ι] {n : ℕ}
namespace GlobalTheory.TransDual
theorem _root_.solution (lam : ι → DomWeight n) (G : ι → Matrix (Fin n) (Fin n) K)
    (T T' P P' : Submodule (𝓞 K) (Pol K ι n)) (hT : T.FG)
    (hD : ∀ x ∈ VV K lam, x ∈ T' ↔ ∀ y ∈ T, pairP lam (fun _ => 1) y x ∈ (1 : Submodule (𝓞 K) K))
    (hP : ∀ F ∈ P, F ∈ VV K lam)
    (hloc : ∀ w : HeightOneSpectrum (𝓞 K), ∃ B B' : ι → GL (Fin n) K,
      (∀ τ, (B τ : Matrix (Fin n) (Fin n) K)ᴴ * G τ * (B' τ : Matrix (Fin n) (Fin n) K) = 1) ∧
      localization₂ (conjPl w).asIdeal P = (localization₂ (conjPl w).asIdeal T).map ((actP lam B).restrictScalars (𝓞 K)) ∧
      localization₂ w.asIdeal P' = (localization₂ w.asIdeal T').map ((actP lam B').restrictScalars (𝓞 K))) :
    Formalism.HermitianLatticesTheory.dual (pairK lam G) (P.comap ((VV K lam).subtype.restrictScalars (𝓞 K))) =
      P'.comap ((VV K lam).subtype.restrictScalars (𝓞 K)) := by
  ext x
  have h1 : x ∈ Formalism.HermitianLatticesTheory.dual (pairK lam G) (P.comap ((VV K lam).subtype.restrictScalars (𝓞 K))) ↔
      ∀ y ∈ P, pairP lam G y x.1 ∈ (1 : Submodule (𝓞 K) K) := by
    have h0 : x ∈ Formalism.HermitianLatticesTheory.dual (pairK lam G) (P.comap ((VV K lam).subtype.restrictScalars (𝓞 K))) ↔
        ∀ y ∈ P.comap ((VV K lam).subtype.restrictScalars (𝓞 K)), pairK lam G y x ∈ (1 : Submodule (𝓞 K) K) := by
      simp [Formalism.HermitianLatticesTheory.dual, Formalism.E.hdual, Submodule.mem_iInf]
    rw [h0]
    constructor
    · intro H y hy
      have := H ⟨y, hP y hy⟩ hy
      rwa [pairK_apply] at this
    · intro H y hy
      rw [pairK_apply]
      exact H _ hy
  have h2 : ∀ w : HeightOneSpectrum (𝓞 K),
      (∀ y ∈ localization₂ (conjPl w).asIdeal P, pairP lam G y x.1 ∈ localization₂ w.asIdeal (1 : Submodule (𝓞 K) K)) ↔
        x.1 ∈ localization₂ w.asIdeal P' := by
    intro w
    obtain ⟨B, B', hB, e1, e2⟩ := hloc w
    have hx : actP lam B' (actP lam B'⁻¹ x.1) = x.1 := by
      rw [← polyAction_mul, mul_inv_cancel, polyAction_one₂]
    have ht : ∀ y, pairP lam G (actP lam B y) x.1 = pairP lam (fun _ => 1) y (actP lam B'⁻¹ x.1) := by
      intro y
      conv_lhs => rw [← hx]
      rw [pairTransport K ι n lam G B B']
      simp only [hB]
    have h3 : x.1 ∈ localization₂ w.asIdeal P' ↔ actP lam B'⁻¹ x.1 ∈ localization₂ w.asIdeal T' := by
      rw [e2]
      constructor
      · rintro ⟨z, hz, hzx⟩
        have hzx' : actP lam B' z = x.1 := hzx
        rw [← hzx', ← polyAction_mul, inv_mul_cancel, polyAction_one₂]
        exact hz
      · intro H
        exact ⟨_, H, hx⟩
    rw [h3, mem_localization_dual (pairP lam fun _ => 1) w (VV K lam) T T' hT hD (polyAction_mem_VV lam _ x.2), e1]
    constructor
    · intro H y hy
      rw [← ht]
      exact H _ ⟨y, hy, rfl⟩
    · rintro H _ ⟨y, hy, rfl⟩
      have := H y hy
      rw [← ht] at this
      exact this
  rw [h1, pair_integral_iff]
  simp only [h2]
  exact ⟨fun H => mem_of_forall_locP P' x.1 H, fun H w => mem_localization_of_mem w H⟩
end GlobalTheory.TransDual
