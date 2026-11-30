-- Prove2me | solution 1 for GlobalTheory.SUCong.skewTr_eq_reduced
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:27:49.787403+00:00
-- url     : https://prove2.me/submissions/d189a199-3141-487d-8b31-e10c75d53b0a

import Mathlib
import Definitions.hex_f8.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodRing
import Definitions.hex_e2.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewTangentReduction
import Theorems.hex_26.hex_72.Thm_GlobalTheory_SUCongRed_red_coe
import Theorems.hex_50.hex_d5.Thm_GlobalTheory_SUCongRed_inPow_one_iff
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
open GlobalTheory.SUCongRed
namespace GlobalTheory.SUCong
theorem _root_.solution {A : Type} [CommRing A] {n : Type} [Fintype n] [DecidableEq n]
    (S : Subring A) (σ : A →+* A) (H : Matrix n n A) (ϖ : A) (τ : Res S ϖ →+* Res S ϖ) :
    ϖ ∈ S → (∀ s ∈ S, σ s ∈ S) → (∀ i j, H i j ∈ S) →
    (∀ a ∈ S, τ (red S ϖ a) = red S ϖ (σ a)) →
    skewTr S σ H ϖ = {Y : Matrix n n (Res S ϖ) | Formalism.UG.cT τ Y * H.map (red S ϖ) +
      H.map (red S ϖ) * Y = 0 ∧ Y.trace = 0} := by
  intro hϖ hσ hH hτ
  set π := Ideal.Quotient.mk (piIdeal S ϖ) with hπ
  let σS : S →+* S := (σ.comp S.subtype).codRestrict S (fun x => hσ x x.2)
  let Hs : Matrix n n S := fun i j => ⟨H i j, hH i j⟩
  have hHs : H = Hs.map S.subtype := by ext i j; rfl
  have hHr : H.map (red S ϖ) = Hs.map π := by
    ext i j; exact red_coe S ϖ (Hs i j)
  have hτS : ∀ s : S, τ (π s) = π (σS s) := by
    intro s
    have := hτ s s.2
    rw [red_coe] at this
    rw [this, ← red_coe]; rfl

  have core : ∀ Xs : Matrix n n S,
      ((∀ i j, InPow S ϖ 1 ((Formalism.UG.cT σ (Xs.map S.subtype) * H + H * Xs.map S.subtype) i j)) ∧
        InPow S ϖ 1 (Xs.map S.subtype).trace) ↔
      (Formalism.UG.cT τ (Xs.map π) * H.map (red S ϖ) + H.map (red S ϖ) * Xs.map π = 0 ∧
        (Xs.map π).trace = 0) := by
    intro Xs
    set Z : Matrix n n S := Formalism.UG.cT σS Xs * Hs + Hs * Xs with hZ
    have e1 : Formalism.UG.cT σ (Xs.map S.subtype) * H + H * Xs.map S.subtype = Z.map S.subtype := by
      have : Z.map S.subtype = S.subtype.mapMatrix Z := rfl
      rw [this, hZ, map_add, map_mul, map_mul, hHs]
      rfl
    have e2 : Formalism.UG.cT τ (Xs.map π) * H.map (red S ϖ) + H.map (red S ϖ) * Xs.map π = Z.map π := by
      have : Z.map π = π.mapMatrix Z := rfl
      rw [this, hZ, map_add, map_mul, map_mul, hHr]
      congr 2
      ext i j
      simp only [Formalism.UG.cT, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.transpose_apply]
      exact hτS (Xs j i)
    have t1 : (Xs.map S.subtype).trace = ((Xs.trace : S) : A) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.map_apply]
      exact (map_sum S.subtype _ _).symm
    have t2 : (Xs.map π).trace = π Xs.trace := by
      simp only [Matrix.trace, Matrix.diag, Matrix.map_apply]
      exact (map_sum π _ _).symm
    rw [e1, e2, t1, t2, inPow_one_iff S ϖ hϖ]
    refine and_congr ?_ Iff.rfl
    constructor
    · intro h; ext i j; exact (inPow_one_iff S ϖ hϖ _).1 (h i j)
    · intro h i j; exact (inPow_one_iff S ϖ hϖ _).2 (congrFun (congrFun h i) j)
  ext Y
  constructor
  · rintro ⟨X, hX, hY, hsk, htr⟩
    let Xs : Matrix n n S := fun i j => ⟨X i j, hX i j⟩
    have hXs : X = Xs.map S.subtype := by ext i j; rfl
    have hYX : Y = Xs.map π := by
      ext i j; rw [hY i j]; exact red_coe S ϖ (Xs i j)
    rw [hXs] at hsk htr
    rw [hYX]
    exact (core Xs).1 ⟨hsk, htr⟩
  · rintro ⟨h1, h2⟩
    choose Xs hXs using fun i j => Ideal.Quotient.mk_surjective (I := piIdeal S ϖ) (Y i j)
    have hYX : Y = (Matrix.of Xs).map π := by ext i j; exact (hXs i j).symm
    rw [hYX] at h1 h2
    obtain ⟨c1, c2⟩ := (core (Matrix.of Xs)).2 ⟨h1, h2⟩
    refine ⟨(Matrix.of Xs).map S.subtype, fun i j => (Xs i j).2, fun i j => ?_, c1, c2⟩
    rw [← hXs i j]; exact (red_coe S ϖ (Xs i j)).symm
end GlobalTheory.SUCong
