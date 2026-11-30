-- Prove2me | solution 1 for GlobalTheory.SkewCount.card_skew_traceless
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:37:29.083806+00:00
-- url     : https://prove2.me/submissions/a023258c-d125-4400-a2e5-6267294ffaef

import Mathlib
import Definitions.hex_f8.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodRing
import Definitions.hex_76.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLieAlgebraFiniteCard
import Theorems.hex_d3.hex_d3.Thm_GlobalTheory_SkewCount_card_ker_linear
import Theorems.hex_5a.hex_b8.Thm_GlobalTheory_SkewCount_bet_mem
import Theorems.hex_f2.hex_32.Thm_GlobalTheory_SkewCount_trace_coord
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
open GlobalTheory GlobalTheory.SkewCount
namespace GlobalTheory.SkewCount
theorem _root_.solution :
    ∀ {R : Type} [CommRing R] {n : Type} [Fintype n] [DecidableEq n] (τ : R →+* R) (k : Subring R)
      (w : R) (Hb H' : Matrix n n R) (q : ℕ), (∀ x ∈ k, τ x = x) → w + τ w = 1 →
      IsUnit (w - τ w) → (∀ x : R, ∃ a ∈ k, ∃ b ∈ k, x = a + b * w) →
      (∀ x ∈ k, x ≠ 0 → ∃ y ∈ k, x * y = 1) → Nat.card k = q → Formalism.UG.cT τ Hb = Hb →
      Hb * H' = 1 →
      Nat.card {Y : Matrix n n R // Formalism.UG.cT τ Y * Hb + Hb * Y = 0 ∧ Y.trace = 0} =
        q ^ (Fintype.card n ^ 2 - 1) := by
  intro R _ n _ _ τ k w Hb H' q hk hw hu hdec hfield hq hHb hinv
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  have h1 : τ w = 1 - w := by linear_combination hw
  have hcT : Formalism.UG.cT τ H' = H' := by
    have h2 : Formalism.UG.cT τ H' * Hb = 1 := by
      have := congrArg (Formalism.UG.cT τ) hinv
      rwa [Formalism.UG.cT_mul, Formalism.UG.cT_one, hHb] at this
    calc Formalism.UG.cT τ H' = Formalism.UG.cT τ H' * (Hb * H') := by rw [hinv, Matrix.mul_one]
      _ = H' := by rw [← Matrix.mul_assoc, h2, Matrix.one_mul]
  have hH' : ∀ i j, τ (H' j i) = H' i j := fun i j => congrFun (congrFun hcT i) j
  have hbm := bet_mem τ k w v hk hv hdec
  let γ : n × n → k := fun p => ⟨bet τ v (H' p.2 p.1 * (1 - w)), hbm _⟩
  by_cases hex : ∃ p, γ p ≠ 0
  · obtain ⟨p, hp⟩ := hex
    have hunit : IsUnit (γ p) := by
      obtain ⟨y, hy, hxy⟩ := hfield (γ p) (γ p).2 (fun h => hp (Subtype.ext h))
      exact ⟨⟨γ p, ⟨y, hy⟩, Subtype.ext hxy, by rw [mul_comm]; exact Subtype.ext hxy⟩, rfl⟩
    have cond : ∀ f : n × n → k,
        (H' * ((skewEquiv τ k w v hk hw hv hdec (n := n)).symm f).1).trace = 0 ↔
          ∑ p, f p * γ p = 0 := by
      intro f
      have hs := trace_coord τ k w v hk hw H' hH' f γ (fun _ => rfl)
      have ht : (H' * ((skewEquiv τ k w v hk hw hv hdec (n := n)).symm f).1).trace =
          ∑ a, ∑ b, H' a b * ((f (b, a) : R) * (1 - w) - (f (a, b) : R) * w) := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
        rfl
      rw [ht, ← Subtype.coe_inj, ZeroMemClass.coe_zero]
      push_cast
      rw [hs]
      constructor
      · intro h; rw [h, zero_mul]
      · intro h
        linear_combination (w - τ w) * h - (∑ a, ∑ b, H' a b *
          ((f (b, a) : R) * (1 - w) - (f (a, b) : R) * w)) * hv
    let E := (leftEquiv τ Hb H' hHb hinv).trans
      ((Equiv.subtypeSubtypeEquivSubtypeInter (fun Z : Matrix n n R => Formalism.UG.cT τ Z = -Z)
          (fun Z => (H' * Z).trace = 0)).symm.trans
        (Equiv.subtypeEquiv (q := fun f : n × n → k => ∑ p, f p * γ p = 0)
          (skewEquiv τ k w v hk hw hv hdec) (fun Z => by
          have := cond (skewEquiv τ k w v hk hw hv hdec Z)
          rwa [Equiv.symm_apply_apply] at this)))
    rw [Nat.card_congr E, card_ker_linear γ p hunit, hq, Fintype.card_prod, sq]
  · push_neg at hex
    have hz : ∀ i j, H' i j = 0 := by
      have E : ∀ i j, H' i j * (1 - w) - H' j i * w = 0 := by
        intro i j
        have h0 : bet τ v (H' i j * (1 - w)) = 0 := congrArg Subtype.val (hex (j, i))
        rw [bet] at h0
        simp only [map_mul, map_sub, map_one, h1, hH'] at h0
        linear_combination (w - τ w) * h0 - (H' i j * (1 - w) - H' j i * w) * hv
      intro i j
      rw [h1] at hv
      linear_combination (-H' i j) * hv - v * (1 - w) * E i j - v * w * E j i
    have h0 : H' = 0 := Matrix.ext hz
    have hsub : Subsingleton (Matrix n n R) := by
      by_cases hn : IsEmpty n
      · exact ⟨fun A B => Matrix.ext fun i => isEmptyElim i⟩
      · obtain ⟨i⟩ := not_isEmpty_iff.mp hn
        have h10 : (1 : R) = 0 := by
          have := congrFun (congrFun hinv i) i
          rw [h0, Matrix.mul_zero, Matrix.one_apply_eq] at this
          exact this.symm
        haveI : Subsingleton R := subsingleton_of_zero_eq_one h10.symm
        exact ⟨fun A B => Matrix.ext fun _ _ => Subsingleton.elim _ _⟩
    rw [Nat.card_of_subsingleton (⟨0, by simp [Formalism.UG.cT]⟩ :
      {Y : Matrix n n R // Formalism.UG.cT τ Y * Hb + Hb * Y = 0 ∧ Y.trace = 0})]
    by_cases hn : IsEmpty n
    · rw [Fintype.card_eq_zero]; simp
    · obtain ⟨i⟩ := not_isEmpty_iff.mp hn
      have h10 : (1 : R) = 0 := by
        have := congrFun (congrFun hinv i) i
        rw [h0, Matrix.mul_zero, Matrix.one_apply_eq] at this
        exact this.symm
      haveI : Subsingleton R := subsingleton_of_zero_eq_one h10.symm
      haveI : Subsingleton k := ⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩
      rw [← hq, Nat.card_of_subsingleton (0 : k), one_pow]
end GlobalTheory.SkewCount
