-- Prove2me | solution 1 for GlobalTheory.SUCong.levMap_mem_skewTr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:40:40.247289+00:00
-- url     : https://prove2.me/submissions/85821003-24d9-430a-9f4f-1d157a78eb5d

import Mathlib
import Definitions.hex_f8.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodRing
import Definitions.hex_48.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelMapMemSkewTrace
import Theorems.hex_28.hex_26.Thm_GlobalTheory_SUCong_LevMem_intM_mul
import Theorems.hex_61.hex_80.Thm_GlobalTheory_SUCong_LevMem_intM_cT
import Theorems.hex_3a.hex_ba.Thm_GlobalTheory_SUCong_LevMem_cancel_pow
import Theorems.hex_ad.hex_47.Thm_GlobalTheory_SUCong_LevMem_cT_one_add_smul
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
open Matrix GlobalTheory.SUCong
open GlobalTheory.SUCong.LevMem
namespace GlobalTheory.SUCong
theorem _root_.solution : ∀ {A : Type} [CommRing A] {n : Type} [Fintype n] [DecidableEq n] (S : Subring A) (σ : A →+* A) (H : Matrix n n A) (ϖ : A) (q k : ℕ), GoodRing S σ ϖ q → GoodForm S σ H → 1 ≤ k → ∀ (g : GL n A), g ∈ congSU S σ H ϖ k → levMap S ϖ k (g : Matrix n n A) ∈ skewTr S σ H ϖ := by
  intro A _ n _ _ S σ H ϖ q k hR hF hk g hg
  obtain ⟨hU, hdet, -, -, hpow⟩ := hg
  obtain ⟨-, hσS, hϖS, hσϖ, hnz, -⟩ := hR
  obtain ⟨hHS, -, -⟩ := hF
  set X : Matrix n n A := fun i j => Classical.choose (hpow i j) with hX
  have hXS : ∀ i j, X i j ∈ S := fun i j => (Classical.choose_spec (hpow i j)).1
  have hXe : ∀ i j, ((g : Matrix n n A) - 1) i j = ϖ ^ k * X i j :=
    fun i j => (Classical.choose_spec (hpow i j)).2
  have hg1 : (g : Matrix n n A) = 1 + ϖ ^ k • X := by
    ext i j
    have := hXe i j
    rw [Matrix.sub_apply] at this
    rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, ← this]; ring
  have hkm : ϖ ^ k = ϖ * ϖ ^ (k - 1) := by rw [← pow_succ']; congr 1; omega
  refine ⟨X, hXS, fun i j => ?_, fun i j => ?_, ?_⟩
  · simp only [levMap, dif_pos (hpow i j)]; rfl
  · have hU' : Formalism.UG.cT σ (g : Matrix n n A) * H * (g : Matrix n n A) = H := hU
    rw [hg1, cT_one_add_smul σ (by rw [map_pow, hσϖ]) X] at hU'
    have hexp : (1 + ϖ ^ k • Formalism.UG.cT σ X) * H * (1 + ϖ ^ k • X) =
        H + ϖ ^ k • (Formalism.UG.cT σ X * H + H * X + ϖ ^ k • (Formalism.UG.cT σ X * H * X)) := by
      simp only [add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_add,
        smul_smul, Matrix.mul_assoc]
      abel
    rw [hexp] at hU'
    have e := congrFun (congrFun hU' i) j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at e
    have e2 : ϖ ^ k * ((Formalism.UG.cT σ X * H) i j + (H * X) i j +
        ϖ ^ k * (Formalism.UG.cT σ X * H * X) i j) = 0 := by linear_combination e
    have e3 := cancel_pow hnz k e2
    have hZ := intM_mul S (intM_mul S (intM_cT S σ hσS hXS) hHS) hXS i j
    refine ⟨-(ϖ ^ (k - 1) * (Formalism.UG.cT σ X * H * X) i j), neg_mem (mul_mem (pow_mem hϖS _) hZ), ?_⟩
    rw [pow_one, Matrix.add_apply]
    linear_combination e3 - (Formalism.UG.cT σ X * H * X) i j * hkm
  · let XS : Matrix n n S := fun i j => ⟨X i j, hXS i j⟩
    let t : S := ⟨ϖ, hϖS⟩ ^ k
    have hd := Matrix.det_one_add_smul t XS
    set c := Polynomial.eval t (1 + (Polynomial.X : Polynomial S) • XS.map Polynomial.C).det.divX.divX
    have hm : S.subtype.mapMatrix (1 + t • XS) = (g : Matrix n n A) := by
      rw [hg1]; ext i j
      by_cases h : i = j
      · subst h; simp [XS, t] <;> rfl
      · simp [XS, t, one_apply, h] <;> rfl
    have h1 : ((1 + t • XS).det : A) = (g : Matrix n n A).det := by
      rw [← hm, ← RingHom.map_det]; rfl
    have h2 : ((1 + t • XS).det : A) = 1 + X.trace * ϖ ^ k + (c : A) * (ϖ ^ k) ^ 2 := by
      rw [hd]; simp [t, XS, Matrix.trace] <;> rfl
    rw [h1, hdet] at h2
    have e3 : ϖ ^ k * (X.trace + ϖ ^ k * c) = 0 := by linear_combination -h2
    have e4 := cancel_pow hnz k e3
    refine ⟨-(ϖ ^ (k - 1) * c), neg_mem (mul_mem (pow_mem hϖS _) c.2), ?_⟩
    rw [pow_one]
    linear_combination e4 - (c : A) * hkm
end GlobalTheory.SUCong
