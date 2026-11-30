-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SatPow.IwFact.elim_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T23:59:41.401566+00:00
-- url     : https://prove2.me/submissions/8d8cc799-e4dd-49d0-ae3f-09194588759b

import Mathlib
import Definitions.hex_6f.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_UnitaryExtremality_SatPowNonvan
import Definitions.hex_c5.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsStrictDom
import Definitions.hex_55.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsPermWOne
import Definitions.hex_42.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemIwUIff
import Definitions.hex_85.hex_09.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryIwahoriFactorization
import Theorems.hex_f1.hex_0b.Thm_GlobalTheory_CompanionTheory_SatPow_IwFact_upI_one
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_a0.hex_74.Thm_GlobalTheory_LFun_SatCompare_heckeLin_apply
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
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
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.LFun.SatCompare.heckeLin_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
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
open GlobalTheory.PRep Formalism.UG GlobalTheory.LFun PositivityTheory.SphericalProduct GlobalTheory.CompanionTheory.SatPow
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SatPow GlobalTheory.CompanionTheory.SatPow.IwFact
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {n : ℕ}
namespace GlobalTheory.CompanionTheory.SatPow.IwFact
theorem _root_.solution {N : Matrix (Fin n) (Fin n) L} (hN : IwM N) (c : Fin n) :
    ∃ E E' : Matrix (Fin n) (Fin n) L, UpI E ∧ E * E' = 1 ∧ IwM (E' * N) ∧
      (∀ a, a < c → (E' * N) a c = 0) ∧ ∀ a b, N c b = 0 → (E' * N) a b = N a b := by
  classical
  obtain ⟨h1, h2, h3⟩ := hN
  have hc0 : N c c ≠ 0 := by
    intro h
    have := h3 c
    rw [h, map_zero] at this
    exact zero_ne_one this
  let x : Fin n → L := fun a => if a < c then N a c / N c c else 0
  have hxa : ∀ a, ¬ a < c → x a = 0 := fun a h => if_neg h
  have hxl : ∀ a, a < c → x a = N a c / N c c := fun a h => if_pos h
  have hxv : ∀ a, Valued.v (x a) ≤ 1 := by
    intro a
    by_cases h : a < c
    · rw [hxl a h, map_div₀, h3 c, div_one]; exact h1 a c
    · rw [hxa a h, map_zero]; exact zero_le'
  have hxc : x c = 0 := hxa c (lt_irrefl c)
  let R : Matrix (Fin n) (Fin n) L := Matrix.vecMulVec x (Pi.single c 1)
  have hR : ∀ a b, R a b = if b = c then x a else 0 := by
    intro a b
    simp [R, Matrix.vecMulVec_apply, Pi.single_apply]
  have hRR : R * R = 0 := by
    ext a b
    rw [Matrix.mul_apply]
    simp [hR, hxc]
  have hRN : ∀ a b, (R * N) a b = x a * N c b := by
    intro a b
    rw [Matrix.mul_apply]
    simp [hR]
  have hE' : ∀ a b, ((1 - R) * N) a b = N a b - x a * N c b := by
    intro a b
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, hRN]
  have hxN : ∀ a b, Valued.v (x a * N c b) ≤ 1 := fun a b => by
    rw [map_mul]
    exact (mul_le_of_le_one_right' (h1 c b)).trans (hxv a)
  refine ⟨1 + R, 1 - R, ⟨fun a b hba => ?_, fun a => ?_, fun a b => ?_⟩, ?_, ⟨fun a b => ?_, fun a b hba => ?_, fun a => ?_⟩,
    fun a ha => ?_, fun a b hb => ?_⟩
  · rw [Matrix.add_apply, Matrix.one_apply_ne hba.ne', hR, zero_add]
    split_ifs with h
    · subst h; exact hxa a (not_lt.2 hba.le)
    · rfl
  · rw [Matrix.add_apply, Matrix.one_apply_eq, hR]
    split_ifs with h
    · subst h; rw [hxc, add_zero]
    · rw [add_zero]
  · rw [Matrix.add_apply]
    refine Valuation.map_add_le _ (upI_one.2.2 a b) ?_
    rw [hR]
    split_ifs
    · exact hxv a
    · rw [map_zero]; exact zero_le'
  · have : (1 + R) * (1 - R) = 1 - R * R := by noncomm_ring
    rw [this, hRR, sub_zero]
  · rw [hE']
    exact Valuation.map_sub_le _ (h1 a b) (hxN a b)
  · rw [hE']
    by_cases h : a < c
    · refine Valuation.map_sub_lt _ (h2 a b hba) ?_
      rw [map_mul]
      exact (mul_le_of_le_one_left' (hxv a)).trans_lt (h2 c b (hba.trans h))
    · rw [hxa a h, zero_mul, sub_zero]
      exact h2 a b hba
  · rw [hE']
    by_cases h : a < c
    · have : Valued.v (x a * N c a) < Valued.v (N a a) := by
        rw [h3 a, map_mul]
        exact (mul_le_of_le_one_left' (hxv a)).trans_lt (h2 c a h)
      rw [Valuation.map_sub_eq_of_lt_left _ this, h3 a]
    · rw [hxa a h, zero_mul, sub_zero]
      exact h3 a
  · rw [hE', hxl a ha]
    field_simp
    simp
  · rw [hE', hb, mul_zero, sub_zero]
end GlobalTheory.CompanionTheory.SatPow.IwFact
