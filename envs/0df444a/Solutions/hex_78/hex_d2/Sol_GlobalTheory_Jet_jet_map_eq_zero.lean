-- Prove2me | solution 1 for GlobalTheory.Jet.jet_map_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T01:53:35.60847+00:00
-- url     : https://prove2.me/submissions/b32b6e36-61bf-404e-87c5-d8543aa69fed

import Mathlib
import Definitions.hex_ee.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ActSingleNeZero
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_eb.hex_7f.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_FirstSlotSliceSlotMixedCasimirZero
import Definitions.hex_1f.hex_9c.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IsCompactInvariantOrthogonalInf
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_cc.hex_7a.Def_Formalism_RealPlaceAnalysis_QuotientSettingHolds
import Definitions.hex_d7.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SymmetricKMapEqZeroOfVminusSlices
import Theorems.hex_d6.hex_25.Thm_GlobalTheory_Jet_slice_sliceIns
import Theorems.hex_c0.hex_c2.Thm_GlobalTheory_Jet_sliceIns_mem
import Theorems.hex_32.hex_fb.Thm_GlobalTheory_Jet_slice_mem_highest_jets
import Theorems.hex_92.hex_d3.Thm_GlobalTheory_Jet_slice_eq_zero_of_compact
import Theorems.hex_31.hex_37.Thm_GlobalTheory_Jet_permute_mem_highest_jets
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_4e.hex_1c.Thm_Formalism_REAL_admissibleArrays_apply_mem
import Theorems.hex_60.hex_77.Thm_Formalism_REAL_admissibleArrays_invariant
import Theorems.hex_d5.hex_06.Thm_Formalism_REAL_compactCasimir_apply
import Theorems.hex_2f.hex_b6.Thm_Formalism_REAL_glRel_kRel
import Theorems.hex_d9.hex_71.Thm_Formalism_REAL_indexArray_ext
import Theorems.hex_84.hex_1d.Thm_Formalism_REAL_inner_eq_sum_firstPositionSlice
import Theorems.hex_45.hex_eb.Thm_Formalism_REAL_inner_permutePositions
import Theorems.hex_b6.hex_06.Thm_Formalism_REAL_kCasSpan
import Theorems.hex_fa.hex_f9.Thm_Formalism_REAL_mem_symmetricArrays
import Theorems.hex_a8.hex_bc.Thm_Formalism_REAL_nPos
import Theorems.hex_1f.hex_59.Thm_Formalism_REAL_permutePositions_apply
import Theorems.hex_b0.hex_34.Thm_Formalism_REAL_re_inner_self_indexArray
import Theorems.hex_2e.hex_54.Thm_Formalism_REAL_typesSplit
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


section
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.Jet
open scoped InnerProductSpace ComplexOrder
noncomputable section
namespace GlobalTheory.Jet
section
variable {V : Type} [AddCommGroup V] [Module ℂ V] {n j : ℕ}
private theorem finiteDimensional_arrV0_of_finiteDimensional_kSpan (ε : Fin n → Bool)
    (E : Fin n → Fin n → Module.End ℂ V) (u : V) (h : FiniteDimensional ℂ (kSpan ε E u)) :
    FiniteDimensional ℂ (arrV0 ε E u j) := by
  let ψ : arrV0 ε E u j →ₗ[ℂ] ((Fin j → Fin n × Fin n) → kSpan ε E u) :=
    LinearMap.pi fun α => LinearMap.codRestrict (kSpan ε E u)
      ((LinearMap.proj α ∘ₗ arrOf V n j) ∘ₗ (arrV0 ε E u j).subtype)
      (fun F => by simpa [arrOf] using admissibleArrays_apply_mem F.2 α)
  refine Module.Finite.of_injective ψ ?_
  intro F G hFG
  apply Subtype.ext
  apply indexArray_ext
  intro α
  have h1 := congrArg Subtype.val (congrFun hFG α)
  simpa [ψ, arrOf] using h1
private theorem permArr_inv_permArr (s : Equiv.Perm (Fin j)) (F : Arr V n j) : permArr V n s⁻¹ (permArr V n s F) = F := by
  apply indexArray_ext
  intro α
  rw [permutePositions_apply, permutePositions_apply]
  simp
end
end GlobalTheory.Jet
end
end

set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.Jet
open scoped InnerProductSpace ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.Jet
namespace GlobalTheory.Jet
theorem _root_.solution : ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] (n : ℕ) (ε : Fin n → Bool) (E : Fin n → Fin n → Module.End ℂ V) (lam : Fin n → ℝ) (g : ℝ) (u : V) (j : ℕ), GlRel E → IsUnitary ε E → KHighest ε E (LamOf ε lam) u → FiniteDimensional ℂ (kSpan ε E u) → (∀ a b : Fin n, a < b → ε a ≠ ε b → g ≤ lam a - lam b) → 2 * (n : ℝ) < g → ∀ T : Arr V n (j + 1) →ₗ[ℂ] V, (∀ F ∈ arrV0 ε E u (j + 1), T F ∈ kSpan ε E u) → (∀ c d, ε c = ε d → ∀ F ∈ arrV0 ε E u (j + 1), T (arrE E (j + 1) c d F) = E c d (T F)) → (∀ F ∈ arrV0 ε E u (j + 1), ∀ s : Equiv.Perm (Fin (j + 1)), T (permArr V n s F) = T F) → (∀ F ∈ arrV0 ε E u (j + 1), (∀ α', sliceLin V n α' F ∈ Vminus ε E (LamOf ε lam) u) → T F = 0) → ∀ F ∈ arrV0 ε E u (j + 1), T F = 0 := by
  intro V _ _ n ε E lam g u j hgl hun hhi hfd hgap hg T hT hE hS hM
  have hsplit := typesSplit V n ε E (LamOf ε lam) u hgl hun hhi hfd
  have hstab := admissibleArrays_invariant ε E u (j + 1)
  let K : Submodule ℂ (Arr V n (j + 1)) := arrV0 ε E u (j + 1) ⊓ LinearMap.ker T
  have memK : ∀ G, G ∈ arrV0 ε E u (j + 1) → T G = 0 → G ∈ K := fun G h1 h2 => ⟨h1, h2⟩

  have key : ∀ f ∈ arrV0 ε E u (j + 1), (∀ k ∈ K, ⟪k, f⟫_ℂ = 0) → f = 0 := by
    intro f hf horth

    have hsym : f ∈ symSub V n (j + 1) := by
      rw [mem_symmetricArrays]
      intro s
      have hGW : permArr V n s f - f ∈ arrV0 ε E u (j + 1) := sub_mem (permute_mem_highest_jets hf s) hf
      have hGT : T (permArr V n s f - f) = 0 := by rw [map_sub, hS f hf s, sub_self]
      have hGK : permArr V n s f - f ∈ K := memK _ hGW hGT
      have hG'K : permArr V n s⁻¹ (permArr V n s f - f) ∈ K :=
        memK _ (permute_mem_highest_jets hGW s⁻¹) (by rw [hS _ hGW s⁻¹, hGT])
      have h1 : ⟪permArr V n s f - f, permArr V n s f⟫_ℂ = 0 := by
        rw [← inner_permutePositions s⁻¹, permArr_inv_permArr]
        exact horth _ hG'K
      have h2 : ⟪permArr V n s f - f, f⟫_ℂ = 0 := horth _ hGK
      have h3 : ⟪permArr V n s f - f, permArr V n s f - f⟫_ℂ = 0 := by
        rw [inner_sub_right, h1, h2, sub_self]
      exact sub_eq_zero.mp (inner_self_eq_zero.mp h3)

    have hplus : ∀ α' : Fin j → Fin n × Fin n, sliceLin V n α' f ∈ Vplus ε E (LamOf ε lam) u := by
      intro α'
      by_cases hα : ∀ i, ε (α' i).1 ≠ ε (α' i).2
      · have hmem : sliceLin V n α' f ∈ Vplus ε E (LamOf ε lam) u ⊔ Vminus ε E (LamOf ε lam) u := by
          rw [hsplit.2]
          exact slice_mem_highest_jets hf α'
        obtain ⟨p, hp, m, hm, hpm⟩ := Submodule.mem_sup.mp hmem
        have hm0 : m ∈ arrV0 ε E u 1 := by
          rw [← hsplit.2]
          exact Submodule.mem_sup_right hm
        have hGW : sliceIns α' m ∈ arrV0 ε E u (j + 1) := sliceIns_mem hα hm0
        have hGT : T (sliceIns α' m) = 0 := by
          apply hM _ hGW
          intro β'
          rw [slice_sliceIns]
          split_ifs
          · exact hm
          · exact Submodule.zero_mem _
        have hin : ⟪sliceIns α' m, f⟫_ℂ = 0 := horth _ (memK _ hGW hGT)
        have hsum : ∑ β' : Fin j → Fin n × Fin n,
            ⟪sliceLin V n β' (sliceIns α' m), sliceLin V n β' f⟫_ℂ = ⟪m, sliceLin V n α' f⟫_ℂ := by
          rw [Finset.sum_eq_single α']
          · rw [slice_sliceIns, if_pos rfl]
          · intro b _ hb
            rw [slice_sliceIns, if_neg hb, inner_zero_left]
          · intro h
            exact absurd (Finset.mem_univ _) h
        rw [inner_eq_sum_firstPositionSlice, hsum, ← hpm, inner_add_right] at hin
        have hmp : ⟪m, p⟫_ℂ = 0 := by
          rw [← inner_conj_symm, hsplit.1 p hp m hm, map_zero]
        rw [hmp, zero_add] at hin
        have hm' : m = 0 := inner_self_eq_zero.mp hin
        rw [← hpm, hm', add_zero]
        exact hp
      · rw [slice_eq_zero_of_compact hf α' hα]
        exact Submodule.zero_mem _
    have hN : f ∈ Formalism.REAL.Nset ε E (LamOf ε lam) u j := by
      unfold Formalism.REAL.Nset
      exact ⟨⟨hf, hsym⟩, (Submodule.mem_iInf _).mpr fun α' => Submodule.mem_comap.mpr (hplus α')⟩

    have hCasW : CasK ε (arrE E (j + 1)) f ∈ arrV0 ε E u (j + 1) := by
      rw [compactCasimir_apply]
      refine Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ => ?_
      split_ifs with hab
      · exact hstab a b hab _ (hstab b a hab.symm _ hf)
      · exact Submodule.zero_mem _
    have hCasT : T (CasK ε (arrE E (j + 1)) f) = CasK ε E (T f) := by
      rw [compactCasimir_apply, compactCasimir_apply, map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      split_ifs with hab
      · rw [hE a b hab _ (hstab b a hab.symm _ hf), hE b a hab.symm _ hf]
      · exact map_zero T
    have hKf : CasK ε E (T f) = ((ckv ε (LamOf ε lam) : ℝ) : ℂ) • T f :=
      kCasSpan V n ε E (LamOf ε lam) u (glRel_kRel ε E hgl) hhi (T f) (hT f hf)
    have hkK : CasK ε (arrE E (j + 1)) f - ((ckv ε (LamOf ε lam) : ℝ) : ℂ) • f ∈ K :=
      memK _ (sub_mem hCasW (Submodule.smul_mem _ _ hf))
        (by rw [map_sub, map_smul, hCasT, hKf, sub_self])
    have hfk : ⟪f, CasK ε (arrE E (j + 1)) f - ((ckv ε (LamOf ε lam) : ℝ) : ℂ) • f⟫_ℂ = 0 := by
      rw [← inner_conj_symm, horth _ hkK, map_zero]
    have hre : (⟪f, CasK ε (arrE E (j + 1)) f⟫_ℂ).re = ckv ε (LamOf ε lam) * ‖f‖ ^ 2 := by
      rw [inner_sub_right, sub_eq_zero] at hfk
      rw [hfk, inner_smul_right, Complex.re_ofReal_mul, re_inner_self_indexArray]

    have hpos := nPos V n ε E lam g u j hgl hun hhi hfd hgap f hN
    rw [hre] at hpos
    have hcoef : 0 < 2 * ((j : ℝ) + 1) * (g - 2 * (n : ℝ)) := by
      have h1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      have h2 : (0 : ℝ) < g - 2 * (n : ℝ) := by linarith
      positivity
    have h4 : 2 * ((j : ℝ) + 1) * (g - 2 * (n : ℝ)) * ‖f‖ ^ 2 ≤ 0 := by nlinarith
    have h5 : ‖f‖ ^ 2 = 0 := le_antisymm (by nlinarith) (by positivity)
    simpa using h5

  haveI : FiniteDimensional ℂ (arrV0 ε E u (j + 1)) := finiteDimensional_arrV0_of_finiteDimensional_kSpan ε E u hfd
  haveI : FiniteDimensional ℂ K := Submodule.finiteDimensional_of_le inf_le_left
  intro F hF
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.exists_add_mem_mem_orthogonal (K := K) F
  have hzW : z ∈ arrV0 ε E u (j + 1) := by
    have hz' : z = F - y := by rw [hyz]; abel
    rw [hz']
    exact sub_mem hF hy.1
  have hz0 : z = 0 := key z hzW (fun k hk => (Submodule.mem_orthogonal K z).mp hz k hk)
  rw [hyz, hz0, add_zero]
  exact hy.2
end GlobalTheory.Jet
