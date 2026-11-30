-- Prove2me | solution 1 for V7.Stage4AboveTwoFinalTrial.eval_dual_shape
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T13:03:24.0731+00:00
-- url     : https://prove2.me/submissions/45228638-66f8-4c19-b772-4628154c3a49

import Definitions.hex_36.hex_a9.Def_V7_Proofs_Stage4AboveTwoFinalTrial_Shapes
import Definitions.hex_eb.hex_03.Def_V7_Proofs_Stage4AboveTwoFinalTrial_Semantics
import Theorems.hex_f3.hex_cc.Thm_V7_Stage4AboveTwoFinalTrial_phaseTwoTrace_succ
import Theorems.hex_39.hex_7d.Thm_V7_Stage4AboveTwoFinalTrial_phaseTwoChecks_succ
import Theorems.hex_2a.hex_89.Thm_V7_Stage4AboveTwoFinalTrial_phaseTwoObs_zero
import Theorems.hex_0b.hex_68.Thm_V7_Stage4AboveTwoFinalTrial_normalizedGradient_phaseTwo
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
import Theorems.hex_d1.hex_74.Thm_V7_Stage3BelowTwoS3F_alpha_row
import Theorems.hex_96.hex_39.Thm_V7_Stage3BelowTwoS3F_coeffB_zero
import Theorems.hex_c8.hex_5c.Thm_V7_Stage3BelowTwoS3F_coeffC_zero
import Theorems.hex_d5.hex_fe.Thm_V7_Stage3BelowTwoS3F_dualQ_succ
import Theorems.hex_07.hex_27.Thm_V7_Stage3BelowTwoS3F_dualQ_zero
import Theorems.hex_5b.hex_67.Thm_V7_Stage3BelowTwoS3F_dualR_succ
import Theorems.hex_fc.hex_c6.Thm_V7_Stage3BelowTwoS3F_dualR_zero
import Theorems.hex_46.hex_48.Thm_V7_Stage3BelowTwoS3F_increment_at
import Theorems.hex_4f.hex_73.Thm_V7_Stage3BelowTwoS3F_increment_of_lt
import Theorems.hex_85.hex_ec.Thm_V7_Stage3BelowTwoS3F_primalState_zero
import Theorems.hex_9c.hex_86.Thm_V7_Stage3BelowTwoS3F_weight_at
import Theorems.hex_67.hex_34.Thm_V7_Stage3BelowTwoS3F_weight_of_lt
import Theorems.hex_58.hex_ab.Thm_V7_Stage4AboveTwoFinalTrial_alpha_row
import Theorems.hex_39.hex_77.Thm_V7_Stage4AboveTwoFinalTrial_coeffB_zero
import Theorems.hex_5e.hex_23.Thm_V7_Stage4AboveTwoFinalTrial_coeffC_zero
import Theorems.hex_a3.hex_10.Thm_V7_Stage4AboveTwoFinalTrial_dualQ_succ
import Theorems.hex_b3.hex_fb.Thm_V7_Stage4AboveTwoFinalTrial_dualQ_zero
import Theorems.hex_1d.hex_66.Thm_V7_Stage4AboveTwoFinalTrial_dualR_succ
import Theorems.hex_4d.hex_61.Thm_V7_Stage4AboveTwoFinalTrial_dualR_zero
import Theorems.hex_c6.hex_70.Thm_V7_Stage4AboveTwoFinalTrial_increment_at
import Theorems.hex_11.hex_4f.Thm_V7_Stage4AboveTwoFinalTrial_increment_of_lt
import Theorems.hex_d0.hex_87.Thm_V7_Stage4AboveTwoFinalTrial_primalState_zero
import Theorems.hex_6a.hex_8a.Thm_V7_Stage4AboveTwoFinalTrial_weight_at
import Theorems.hex_5c.hex_7c.Thm_V7_Stage4AboveTwoFinalTrial_weight_of_lt
attribute [local simp] O3.Stage2RouteD.dualityMap_zero
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right
attribute [local simp] V7.Stage3BelowTwoS3F.alpha_row
attribute [local simp] V7.Stage3BelowTwoS3F.coeffB_zero
attribute [local simp] V7.Stage3BelowTwoS3F.coeffC_zero
attribute [local simp] V7.Stage3BelowTwoS3F.dualQ_zero
attribute [local simp] V7.Stage3BelowTwoS3F.dualR_zero
attribute [local simp] V7.Stage3BelowTwoS3F.increment_at
attribute [local simp] V7.Stage3BelowTwoS3F.increment_of_lt
attribute [local simp] V7.Stage3BelowTwoS3F.primalState_zero
attribute [local simp] V7.Stage3BelowTwoS3F.weight_at
attribute [local simp] V7.Stage3BelowTwoS3F.weight_of_lt
attribute [local simp] V7.Stage4AboveTwoFinalTrial.alpha_row
attribute [local simp] V7.Stage4AboveTwoFinalTrial.coeffB_zero
attribute [local simp] V7.Stage4AboveTwoFinalTrial.coeffC_zero
attribute [local simp] V7.Stage4AboveTwoFinalTrial.dualQ_zero
attribute [local simp] V7.Stage4AboveTwoFinalTrial.dualR_zero
attribute [local simp] V7.Stage4AboveTwoFinalTrial.increment_at
attribute [local simp] V7.Stage4AboveTwoFinalTrial.increment_of_lt
attribute [local simp] V7.Stage4AboveTwoFinalTrial.primalState_zero
attribute [local simp] V7.Stage4AboveTwoFinalTrial.weight_at
attribute [local simp] V7.Stage4AboveTwoFinalTrial.weight_of_lt


attribute [local simp] V7.Stage4AboveTwoFinalTrial.phaseTwoObs_zero

set_option autoImplicit true
open V7 V7.Stage4AboveTwoFinalTrial
open V7.Stage3BelowTwoS3F
attribute [local instance] V7.Stage4AboveTwoFinalTrial.semanticsPropDecidable
namespace V7.Stage4AboveTwoFinalTrial
theorem _root_.solution (p eps M D : ℝ) (x0 : Point d)
    (oracle : PairOracle d) (k fuel : ℕ) (G : VectorSeq d)
    (horizonEq : k + fuel = nD p eps M D)
    (hP : ∀ j < nF p eps M D, cocoPairHolds p M
      (phaseOneObs p eps M D x0 oracle j)
      (phaseOneObs p eps M D x0 oracle (j + 1)))
    (hQ : ∀ j < k, cocoPairHolds p M
      (phaseTwoObs p eps M D x0 oracle j)
      (phaseTwoObs p eps M D x0 oracle (j + 1)))
    (hG : ∀ i ≤ k, G i =
      (phaseTwoOracle p eps M D x0 oracle).gradient
        (dualQ p (etaD p eps M D) (nD p eps M D)
          (phaseTwoOracle p eps M D x0 oracle) i))
    (hlarge : eps < lpNorm (conjugateExponent p)
      (phaseTwoObs p eps M D x0 oracle k).gradient) :
    ∃ m₁ m₂, FullShape p eps M D x0 oracle
      (Program.eval oracle fuel
        (dualProgram p eps M D (etaD p eps M D) (nD p eps M D) k
          (phaseTwoCenter p eps M D x0 oracle)
          (dualQ p (etaD p eps M D) (nD p eps M D)
            (phaseTwoOracle p eps M D x0 oracle) k)
          (dualR p (etaD p eps M D) (nD p eps M D)
            (phaseTwoOracle p eps M D x0 oracle) k)
          G (phaseTwoObs p eps M D x0 oracle k)
          (allChecks p eps M D x0 oracle (nF p eps M D) k) fuel)
        (phaseOneNewTrace p eps M D x0 oracle (nF p eps M D) ++
          phaseTwoNewTrace p eps M D x0 oracle k)) m₁ m₂ := by
  induction fuel generalizing k G with
  | zero =>
      have hk : k = nD p eps M D := by omega
      subst k
      exact ⟨nF p eps M D, nD p eps M D, FullShape.radius hP hQ hlarge⟩
  | succ fuel ih =>
      have hklt : k < nD p eps M D := by omega
      rw [dualProgram, Program.eval]
      let eta := etaD p eps M D
      let nd := nD p eps M D
      let oracle₂ := phaseTwoOracle p eps M D x0 oracle
      let qNext := dualQ p eta nd oracle₂ k -
        increment p eta nd (nd - 1 - k) • aboveMirrorMap p (dualR p eta nd oracle₂ k)
      have hqNext : qNext = dualQ p eta nd oracle₂ (k + 1) := by
        dsimp [qNext]
        rw [dualQ_succ]
      have hobs : oracle.observe (phaseTwoCenter p eps M D x0 oracle + D • qNext) =
          phaseTwoObs p eps M D x0 oracle (k + 1) := by
        rw [hqNext]
        rfl
      rw [hobs]
      by_cases hsmall : lpNorm (conjugateExponent p)
          (phaseTwoObs p eps M D x0 oracle (k + 1)).gradient ≤ eps
      · rw [if_pos hsmall]
        refine ⟨nF p eps M D, k + 1, ?_⟩
        simpa [Program.eval, phaseTwoTrace_succ, allChecks, phaseTwoChecks_succ,
          Nat.add_sub_cancel] using FullShape.dualSuccess (p := p) (eps := eps)
            (M := M) (D := D) (x0 := x0) (oracle := oracle) (k + 1)
            (by omega) (by omega) hP (by
              intro j hj; exact hQ j (by omega)) hsmall
      · rw [if_neg hsmall]
        have hlargeNext : eps < lpNorm (conjugateExponent p)
            (phaseTwoObs p eps M D x0 oracle (k + 1)).gradient := lt_of_not_ge hsmall
        by_cases hguard : cocoPairHolds p M
            (phaseTwoObs p eps M D x0 oracle k)
            (phaseTwoObs p eps M D x0 oracle (k + 1))
        · rw [if_pos hguard]
          let GNext : VectorSeq d := fun i => if i = k + 1 then
            normalizedGradient M D (phaseTwoObs p eps M D x0 oracle (k + 1)) else G i
          have hGNext : ∀ i ≤ k + 1, GNext i = oracle₂.gradient
              (dualQ p eta nd oracle₂ i) := by
            intro i hi
            by_cases hieq : i = k + 1
            · subst i
              simp [GNext, normalizedGradient_phaseTwo, eta, nd, oracle₂]
            · simp [GNext, hieq, hG i (by omega), eta, nd, oracle₂]
          have hrNext : dualR p eta nd oracle₂ k - weightedSum (k + 2)
                (fun i => coeffB p eta nd (nd - i) (nd - 1 - k)) GNext =
              dualR p eta nd oracle₂ (k + 1) := by
            rw [dualR_succ]
            congr 1
            ext j
            simp only [weightedSum]
            apply Finset.sum_congr rfl
            intro i hi
            rw [hGNext i (by have := Finset.mem_range.mp hi; omega)]
          have hQnext : ∀ j < k + 1, cocoPairHolds p M
              (phaseTwoObs p eps M D x0 oracle j)
              (phaseTwoObs p eps M D x0 oracle (j + 1)) := by
            intro j hj
            by_cases hjk : j = k
            · subst j; exact hguard
            · exact hQ j (by omega)
          have hrec := ih (k + 1) GNext (by omega) hQnext hGNext hlargeNext
          simpa [dualQ_succ, GNext, hrNext, phaseTwoTrace_succ, allChecks,
            phaseTwoChecks_succ, List.append_assoc, eta, nd, oracle₂] using hrec
        · rw [if_neg hguard]
          refine ⟨nF p eps M D, k + 1, ?_⟩
          simpa [Program.eval, phaseTwoTrace_succ, allChecks, phaseTwoChecks_succ,
            List.append_assoc, Nat.add_sub_cancel] using
            FullShape.dualScale (p := p) (eps := eps) (M := M) (D := D)
              (x0 := x0) (oracle := oracle) (k + 1) (by omega) (by omega) hP
              (by intro j hj; exact hQ j (by omega)) hlargeNext hguard
end V7.Stage4AboveTwoFinalTrial
