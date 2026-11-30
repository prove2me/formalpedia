-- Prove2me | solution 1 for GlobalTheory.hform_exists_unit_value
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:36:41.099232+00:00
-- url     : https://prove2.me/submissions/ac864c13-07ce-4dd9-80c2-5f38830ad0cf

import Mathlib
import Definitions.hex_f8.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodRing
import Definitions.hex_ab.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianFormHasUnitVector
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
open Matrix
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {R : Type} [CommRing R] {n : Type} [Fintype n] [DecidableEq n]
    [Nonempty n] (τ : R →+* R) (H H' : Matrix n n R) (p w v : R) (hinv : ∀ a, τ (τ a) = a)
    (hw : w + τ w = 1) (hwv : (w - τ w) * v = 1) (hH : Formalism.UG.cT τ H = H) (hHH' : H * H' = 1)
    (hloc : ∀ a, τ a = a → (¬ ∃ s, a = p * s) → IsUnit a) (hp : ¬ ∃ s, p * s = 1) :
    ∃ e : n → R, IsUnit (Formalism.UG.hform τ H e e) := by
  have hHij : ∀ i j, τ (H j i) = H i j := fun i j => by
    have := congrFun (congrFun hH i) j
    simpa [Formalism.UG.cT] using this
  have hsymm : ∀ x y, Formalism.UG.hform τ H y x = τ (Formalism.UG.hform τ H x y) := by
    intro x y
    simp only [Formalism.UG.hform, map_sum, map_mul, hinv]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hHij]; ring
  have haddL : ∀ x y z, Formalism.UG.hform τ H (x + y) z = Formalism.UG.hform τ H x z + Formalism.UG.hform τ H y z := by
    intro x y z
    simp only [Formalism.UG.hform, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  have haddR : ∀ x y z, Formalism.UG.hform τ H z (x + y) = Formalism.UG.hform τ H z x + Formalism.UG.hform τ H z y := by
    intro x y z
    simp only [Formalism.UG.hform, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  have hsmulL : ∀ (c : R) x y, Formalism.UG.hform τ H (c • x) y = τ c * Formalism.UG.hform τ H x y := by
    intro c x y
    simp only [Formalism.UG.hform, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  have hsmulR : ∀ (c : R) x y, Formalism.UG.hform τ H x (c • y) = c * Formalism.UG.hform τ H x y := by
    intro c x y
    simp only [Formalism.UG.hform, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  by_contra hne
  push_neg at hne

  have hdiag : ∀ e, ∃ s, Formalism.UG.hform τ H e e = p * s := by
    intro e
    by_contra hns
    exact hne e (hloc _ (hsymm e e).symm hns)

  have hall : ∀ x y, ∃ s, Formalism.UG.hform τ H x y = p * s := by
    intro x y
    have e1 : Formalism.UG.hform τ H x y + τ (Formalism.UG.hform τ H x y) =
        Formalism.UG.hform τ H (x + y) (x + y) - Formalism.UG.hform τ H x x - Formalism.UG.hform τ H y y := by
      simp only [haddL, haddR]
      rw [hsymm x y]; ring
    have e2 : τ w * Formalism.UG.hform τ H x y + w * τ (Formalism.UG.hform τ H x y) =
        Formalism.UG.hform τ H (w • x + y) (w • x + y) - Formalism.UG.hform τ H (w • x) (w • x)
        - Formalism.UG.hform τ H y y := by
      simp only [haddL, haddR, hsmulL, hsmulR]
      rw [hsymm x y]; ring
    obtain ⟨a1, ha1⟩ := hdiag (x + y)
    obtain ⟨a2, ha2⟩ := hdiag x
    obtain ⟨a3, ha3⟩ := hdiag y
    obtain ⟨b1, hb1⟩ := hdiag (w • x + y)
    obtain ⟨b2, hb2⟩ := hdiag (w • x)
    have key : Formalism.UG.hform τ H x y = v * (w * (Formalism.UG.hform τ H x y + τ (Formalism.UG.hform τ H x y))
        - (τ w * Formalism.UG.hform τ H x y + w * τ (Formalism.UG.hform τ H x y))) := by
      have : w * (Formalism.UG.hform τ H x y + τ (Formalism.UG.hform τ H x y))
          - (τ w * Formalism.UG.hform τ H x y + w * τ (Formalism.UG.hform τ H x y))
          = (w - τ w) * Formalism.UG.hform τ H x y := by ring
      rw [this, ← mul_assoc, mul_comm v, hwv, one_mul]
    refine ⟨v * (w * (a1 - a2 - a3) - (b1 - b2 - a3)), ?_⟩
    rw [key, e1, e2, ha1, ha2, ha3, hb1, hb2]; ring
  have hHp : ∀ i j, ∃ s, H i j = p * s := by
    intro i j
    have : Formalism.UG.hform τ H (Pi.single i 1) (Pi.single j 1) = H i j := by
      simp [Formalism.UG.hform, Pi.single_apply]
    rw [← this]; exact hall _ _
  choose c hc using hHp
  obtain ⟨i0⟩ := ‹Nonempty n›
  apply hp
  refine ⟨∑ k, c i0 k * H' k i0, ?_⟩
  have h1 := congrFun (congrFun hHH' i0) i0
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
  rw [← h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hc]; ring
end GlobalTheory
