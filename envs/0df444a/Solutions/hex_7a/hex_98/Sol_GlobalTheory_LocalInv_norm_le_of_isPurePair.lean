-- Prove2me | solution 1 for GlobalTheory.LocalInv.norm_le_of_isPurePair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T02:48:04.814732+00:00
-- url     : https://prove2.me/submissions/58614910-247f-433b-bf3a-e7a43fb21c2f

import Mathlib
import Definitions.hex_18.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RankOneUnitary
import Definitions.hex_54.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeightRegularOfExt
import Definitions.hex_62.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PowFinrankEqZeroOfIsNilpotent
import Theorems.hex_b6.hex_6d.Thm_GlobalTheory_LocalInv_pow_finrank_eq_zero_of_isNilpotent
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_e8.hex_aa.Thm_GlobalTheory_WeilDeligne_WD_lpChar_mk
import Theorems.hex_39.hex_25.Thm_GlobalTheory_WeilDeligne_WD_lpDim_lpSp
import Theorems.hex_4c.hex_20.Thm_GlobalTheory_WeilDeligne_WD_lpDim_mk
import Theorems.hex_3c.hex_d9.Thm_GlobalTheory_WeilDeligne_WD_lpDual_mk
import Theorems.hex_e5.hex_23.Thm_GlobalTheory_WeilDeligne_WD_lpSum_mk
import Theorems.hex_4e.hex_e9.Thm_GlobalTheory_WeilDeligne_WD_unr_mk
import Theorems.hex_d3.hex_52.Thm_GlobalTheory_WeilDeligne_coe_qPow
import Theorems.hex_35.hex_23.Thm_GlobalTheory_WeilDeligne_deg_ineIncl
import Theorems.hex_d8.hex_27.Thm_GlobalTheory_WeilDeligne_qPow_zero
import Theorems.hex_c7.hex_c3.Thm_GlobalTheory_WeilDeligne_unrChar_apply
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
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpChar_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_lpSp
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDual_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpSum_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.unr_mk
attribute [local simp] GlobalTheory.WeilDeligne.coe_qPow
attribute [local simp] GlobalTheory.WeilDeligne.deg_ineIncl
attribute [local simp] GlobalTheory.WeilDeligne.qPow_zero
attribute [local simp] GlobalTheory.WeilDeligne.unrChar_apply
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
open Module Polynomial
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain
open GlobalTheory.WeilDeligne
open GlobalTheory GlobalTheory.LocalInv
namespace GlobalTheory.LocalInv
theorem _root_.solution {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {q : ℝ} (hq : 1 < q) {f N : End ℂ V} (hN : IsNilpotent N) (hp : IsPurePair q f N) {α : ℂ}
    (hα : f.HasEigenvalue α) :
    q ^ (-(((finrank ℂ V : ℝ) - 1) / 2)) ≤ ‖α‖ ∧ ‖α‖ ≤ q ^ (((finrank ℂ V : ℝ) - 1) / 2) := by
  obtain ⟨v, hv⟩ := hα.exists_hasEigenvector
  have hmem : ∀ r : ℝ, ‖α‖ = r → v ∈ absSpace f r := fun r hr =>
    Submodule.mem_iSup_of_mem α (Submodule.mem_iSup_of_mem hr hv.1)

  obtain ⟨i, hi⟩ : ∃ i : ℤ, ‖α‖ = q ^ ((i : ℝ) / 2) := by
    by_contra hc
    push_neg at hc
    have hle : (⨆ i : ℤ, absSpace f (q ^ ((i : ℝ) / 2))) ≤ ⨆ (β : ℂ) (_ : β ≠ α), f.eigenspace β := by
      refine iSup_le fun i => iSup₂_le fun β hβ => le_iSup₂_of_le β (fun h => hc i (h ▸ hβ)) le_rfl
    rw [hp.1] at hle
    have hd := (f.eigenspaces_iSupIndep α)
    have hv0 : v ∈ (⨆ (β : ℂ) (_ : β ≠ α), f.eigenspace β) := hle Submodule.mem_top
    exact hv.2 ((Submodule.disjoint_def.mp hd) v hv.1 hv0)

  set j := i.natAbs with hj
  have hNj : N ^ j ≠ 0 := by
    intro h0
    rcases le_or_gt 0 i with h | h
    · have hij : (i : ℝ) = (j : ℝ) := by
        rw [hj, Nat.cast_natAbs, Int.cast_abs, abs_of_nonneg (by exact_mod_cast h)]
      obtain ⟨u, -, hu⟩ := (hp.2 j).surjOn (hmem _ (by rw [hi, hij]))
      rw [h0, LinearMap.zero_apply] at hu
      exact hv.2 hu.symm
    · have hij : (i : ℝ) / 2 = -(j : ℝ) / 2 := by
        rw [hj, Nat.cast_natAbs, Int.cast_abs, abs_of_neg (by exact_mod_cast h)]; ring
      have h1 := (hp.2 j).injOn (hmem _ (by rw [hi, hij])) (Submodule.zero_mem _)
        (by rw [h0]; simp)
      exact hv.2 h1
  have hjd : j + 1 ≤ finrank ℂ V := by
    by_contra hc
    exact hNj (pow_eq_zero_of_le (by omega) (pow_finrank_eq_zero_of_isNilpotent hN))
  have hjr : ((j : ℕ) : ℝ) ≤ (finrank ℂ V : ℝ) - 1 := by
    have : ((j + 1 : ℕ) : ℝ) ≤ (finrank ℂ V : ℝ) := by exact_mod_cast hjd
    push_cast at this; linarith
  have habs : |(i : ℝ)| = (j : ℝ) := by rw [hj, Nat.cast_natAbs, Int.cast_abs]
  have h1 : (i : ℝ) ≤ (finrank ℂ V : ℝ) - 1 := (le_abs_self _).trans (habs ▸ hjr)
  have h2 : -((finrank ℂ V : ℝ) - 1) ≤ (i : ℝ) := by
    have := neg_abs_le (i : ℝ); rw [habs] at this; linarith
  rw [hi]
  exact ⟨Real.rpow_le_rpow_of_exponent_le hq.le (by linarith),
    Real.rpow_le_rpow_of_exponent_le hq.le (by linarith)⟩
end GlobalTheory.LocalInv
