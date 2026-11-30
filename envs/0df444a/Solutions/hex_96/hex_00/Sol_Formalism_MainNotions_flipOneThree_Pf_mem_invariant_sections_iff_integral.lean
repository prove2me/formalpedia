-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.mem_invariant_sections_iff_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T14:17:47.528642+00:00
-- url     : https://prove2.me/submissions/d315b97b-e556-4555-8215-1f09edd2e056

import Definitions.hex_ec.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_CloudADef
import Definitions.hex_17.hex_50.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_CloudIso
import Definitions.hex_15.hex_dd.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_MemInvariantSectionsTwoWeightIff
import Definitions.hex_19.hex_8a.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_CcDualWtAnti
import Definitions.hex_0e.hex_12.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_Tensor
import Definitions.hex_be.hex_cf.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LDrowLemmas
import Definitions.hex_4b.hex_e3.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LClosedeqLemmas
import Definitions.hex_de.hex_8f.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_MemInvariantSectionsIffIntegral
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_b0.hex_da.Thm_Formalism_FrobeniusOrbits_Principal_sum_comm
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e5.hex_c4.Thm_Formalism_GradedWeylDivisibility_dualWeylRowStable
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_89.hex_0c.Thm_Formalism_MainNotions_G_LatticeSystems_la_rowAct_map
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


section
noncomputable section
namespace Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames Formalism.GradedWeylDivisibility MvPolynomial Formalism.MainNotions.G.LatticeSystems
section Gen
variable {O K : Type} [CommRing O] [Field K] [Algebra O K]
private theorem rowAct_mul_lemma_0 {k n : ℕ} (g h : Matrix (Fin k) (Fin k) K) (F : MvPolynomial (Fin k × Fin n) K) :
    rowAct K g (rowAct K h F) = rowAct K (h * g) F := by
  have e : (rowAct K (n := n) g).comp (rowAct K (n := n) h) = rowAct K (n := n) (h * g) := by
    apply MvPolynomial.algHom_ext
    intro v
    simp only [AlgHom.comp_apply, rowAct, aeval_X, map_sum, map_mul, aeval_C, algebraMap_eq,
      Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => ?_))
    ring
  exact AlgHom.congr_fun e F
private theorem mem_nablaLTw_lemma (m : ℕ) (lam : Fin (m + 1) → ℤ) (g : Matrix (Fin (m + 1)) (Fin (m + 1)) K)
    (hg : IsUnit g.det) (F : MvPolynomial (Fin (m + 1) × Fin (m + 1)) K) :
    F ∈ nablaLTw O K m lam g ↔ g.det ^ (lam (Fin.last m)) • rowAct K g F ∈ intO O (m + 1) (nuOf lam) := by
  have hd : g.det ≠ 0 := hg.ne_zero
  constructor
  · intro hF
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hF
    have hy' : rowAct K g y ∈ intO O (m + 1) (nuOf lam) := hy
    show g.det ^ (lam (Fin.last m)) • rowAct K g (g.det ^ (-lam (Fin.last m)) • y) ∈ intO O (m + 1) (nuOf lam)
    rw [map_smul, smul_smul, ← zpow_add₀ hd, add_neg_cancel, zpow_zero, one_smul]
    exact hy'
  · intro hF
    refine Submodule.mem_map.mpr ⟨g.det ^ (lam (Fin.last m)) • F, ?_, ?_⟩
    · show rowAct K g (g.det ^ (lam (Fin.last m)) • F) ∈ intO O (m + 1) (nuOf lam)
      rw [map_smul]
      exact hF
    · show g.det ^ (-lam (Fin.last m)) • (g.det ^ (lam (Fin.last m)) • F) = F
      rw [smul_smul, ← zpow_add₀ hd, neg_add_cancel, zpow_zero, one_smul]
private theorem colSpan_le_lemma_2 {k : ℕ} (g g' : Matrix (Fin k) (Fin k) K) (h : colSpan O g' ≤ colSpan O g) :
    ∃ A : Matrix (Fin k) (Fin k) O, g' = g * A.map (algebraMap O K) := by
  have hc : ∀ c : Fin k, ∃ a : Fin k → O, ∑ b, a b • (fun i => g i b) = fun i => g' i c := by
    intro c
    exact (Submodule.mem_span_range_iff_exists_fun O).mp (h (Submodule.subset_span ⟨c, rfl⟩))
  choose a ha using hc
  refine ⟨Matrix.of fun b c => a c b, ?_⟩
  ext i c
  rw [Matrix.mul_apply, ← congrFun (ha c) i, Finset.sum_apply]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  simp [Algebra.smul_def, mul_comm]
private theorem step_lemma_3 (hinj : Function.Injective (algebraMap O K)) (m : ℕ) (lam : Fin (m + 1) → ℤ)
    (g g' : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (hg : IsUnit g.det) (hsp : colSpan O g = colSpan O g')
    (F : MvPolynomial (Fin (m + 1) × Fin (m + 1)) K)
    (hF : g.det ^ (lam (Fin.last m)) • rowAct K g F ∈ intO O (m + 1) (nuOf lam)) :
    g'.det ^ (lam (Fin.last m)) • rowAct K g' F ∈ intO O (m + 1) (nuOf lam) := by
  obtain ⟨A, hA⟩ := colSpan_le_lemma_2 (O := O) g g' (le_of_eq hsp.symm)
  obtain ⟨B, hB⟩ := colSpan_le_lemma_2 (O := O) g' g (le_of_eq hsp)
  have h1 : g * (A * B).map (algebraMap O K) = g * 1 := by
    rw [Matrix.map_mul, ← Matrix.mul_assoc, ← hA, ← hB, Matrix.mul_one]
  have h2 : (A * B).map (algebraMap O K) = 1 := by
    have h3 := congrArg (fun M => g⁻¹ * M) h1
    simpa only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul g hg, Matrix.one_mul] using h3
  have hAB : A * B = 1 := by
    ext i j
    apply hinj
    have h4 := congrFun (congrFun h2 i) j
    rw [Matrix.map_apply] at h4
    rw [h4, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  have hAB' : A.det * B.det = 1 := by rw [← Matrix.det_mul, hAB, Matrix.det_one]
  have hdet : IsUnit A.det := ⟨⟨A.det, B.det, hAB', by rw [mul_comm]; exact hAB'⟩, rfl⟩
  obtain ⟨u, hu⟩ := hdet
  obtain ⟨z, hz, hzF⟩ := Submodule.mem_map.mp hF
  subst hA
  rw [Matrix.det_mul, mul_zpow, ← rowAct_mul_lemma_0 (A.map (algebraMap O K)) g F, mul_comm (g.det ^ _),
    ← smul_smul, ← map_smul, ← hzF]
  have e1 : (A.map (algebraMap O K)).det = algebraMap O K A.det := by
    rw [RingHom.map_det]
    rfl
  have e2 : (algebraMap O K (u : O)) ^ (lam (Fin.last m)) = algebraMap O K ((u ^ (lam (Fin.last m)) : Oˣ) : O) := by
    have e3 : ((Units.map (algebraMap O K).toMonoidHom u : Kˣ) : K) = algebraMap O K (u : O) := rfl
    rw [← e3, ← Units.val_zpow_eq_zpow_val, ← map_zpow]
    rfl
  rw [e1, ← hu, e2, algebraMap_smul K]
  apply Submodule.smul_mem
  refine Submodule.mem_map.mpr ⟨rowAct O A z, dualWeylRowStable O (m + 1) (m + 1) (nuOf lam) A z hz, ?_⟩
  show map (algebraMap O K) (rowAct O A z) = rowAct K (A.map (algebraMap O K)) (map (algebraMap O K) z)
  rw [la_rowAct_map]
end Gen
end Formalism.MainNotions.flipOneThree.Pf
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames Formalism.GradedWeylDivisibility MvPolynomial Formalism.MainNotions.G.LatticeSystems
variable {O K : Type} [CommRing O] [Field K] [Algebra O K]
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution (hinj : Function.Injective (algebraMap O K)) (m : ℕ) (lam : Fin (m + 1) → ℤ) (hlam : Antitone lam)
    (g : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (hg : IsUnit g.det) (F : MvPolynomial (Fin (m + 1) × Fin (m + 1)) K) :
    F ∈ H0 O m lam (colSpan O g) ↔ g.det ^ (lam (Fin.last m)) • rowAct K g F ∈ intO O (m + 1) (nuOf lam) := by
  simp only [H0, if_pos hlam, Submodule.mem_iInf]
  constructor
  · intro h
    exact (mem_nablaLTw_lemma (O := O) m lam g hg F).mp (h g ⟨hg, rfl⟩)
  · intro h g' hg'
    exact (mem_nablaLTw_lemma (O := O) m lam g' hg'.1 F).mpr (step_lemma_3 hinj m lam g g' hg hg'.2 F h)
end Formalism.MainNotions.flipOneThree.Pf
