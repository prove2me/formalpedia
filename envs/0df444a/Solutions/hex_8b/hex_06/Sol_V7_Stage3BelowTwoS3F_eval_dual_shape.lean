-- Prove2me | solution 1 for V7.Stage3BelowTwoS3F.eval_dual_shape
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T22:56:12.440979+00:00
-- url     : https://prove2.me/submissions/2b545a2e-e8b5-4fc8-8013-3c90f8c10669

import Definitions.hex_19.hex_a4.Def_V7_Proofs_Stage3BelowTwoS3F_Shapes
import Definitions.hex_65.hex_f6.Def_V7_Proofs_Stage3BelowTwoS3F_Semantics
import Theorems.hex_f4.hex_a9.Thm_V7_Stage3BelowTwoS3F_phaseTwoTrace_succ
import Theorems.hex_80.hex_a1.Thm_V7_Stage3BelowTwoS3F_phaseTwoChecks_succ
import Theorems.hex_46.hex_4a.Thm_V7_Stage3BelowTwoS3F_phaseTwoObs_zero
import Theorems.hex_9f.hex_48.Thm_V7_Stage3BelowTwoS3F_normalizedGradient_phaseTwo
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


attribute [local simp] V7.Stage3BelowTwoS3F.phaseTwoObs_zero

set_option autoImplicit true
open V7 V7.Stage3BelowTwoS3F
attribute [local instance] V7.Stage3BelowTwoS3F.semanticsPropDecidable
namespace V7.Stage3BelowTwoS3F
theorem _root_.solution (p eps M D : ℝ) (x0 : Point d)
    (oracle : PairOracle d) (k fuel : ℕ) (G : VectorSeq d)
    (horizonEq : k + fuel = horizon p eps M D)
    (hP : ∀ j < horizon p eps M D, cocoPairHolds p M
      (phaseOneObs p eps M D x0 oracle j)
      (phaseOneObs p eps M D x0 oracle (j + 1)))
    (hQ : ∀ j < k, cocoPairHolds p M
      (phaseTwoObs p eps M D x0 oracle j)
      (phaseTwoObs p eps M D x0 oracle (j + 1)))
    (hG : ∀ i ≤ k, G i =
      (phaseTwoOracle p eps M D x0 oracle).gradient
        (dualQ p (horizon p eps M D)
          (phaseTwoOracle p eps M D x0 oracle) i))
    (hlarge : eps < lpNorm (conjugateExponent p)
      (phaseTwoObs p eps M D x0 oracle k).gradient) :
    let n := horizon p eps M D
    let oracle₂ := phaseTwoOracle p eps M D x0 oracle
    ∃ m₁ m₂, FullShape p eps M D x0 oracle
      (Program.eval oracle fuel
        (dualProgram p eps M D n k (phaseTwoCenter p eps M D x0 oracle)
          (dualQ p n oracle₂ k) (dualR p n oracle₂ k) G
          (phaseTwoObs p eps M D x0 oracle k)
          (allChecks p eps M D x0 oracle n k) fuel)
        (phaseOneNewTrace p eps M D x0 oracle n ++
          phaseTwoNewTrace p eps M D x0 oracle k)) m₁ m₂ := by
  dsimp only
  induction fuel generalizing k G with
  | zero =>
      have hk : k = horizon p eps M D := by omega
      subst k
      exact ⟨horizon p eps M D, horizon p eps M D,
        FullShape.radius hP hQ hlarge⟩
  | succ fuel ih =>
      have hklt : k < horizon p eps M D := by omega
      rw [dualProgram, Program.eval]
      let n := horizon p eps M D
      let oracle₂ := phaseTwoOracle p eps M D x0 oracle
      let qNext := dualQ p n oracle₂ k -
        increment n (n - 1 - k) • belowMirrorMap p (dualR p n oracle₂ k)
      have hqNext : qNext = dualQ p n oracle₂ (k + 1) := by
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
        have hm0 : 0 < k + 1 := by omega
        have hmn : k + 1 ≤ horizon p eps M D := by omega
        refine ⟨horizon p eps M D, k + 1, ?_⟩
        simpa [Program.eval, phaseTwoTrace_succ, allChecks, phaseTwoChecks_succ,
          Nat.add_sub_cancel] using FullShape.dualSuccess (p := p) (eps := eps)
            (M := M) (D := D) (x0 := x0) (oracle := oracle)
            (k + 1) hm0 hmn hP (by
              intro j hj
              exact hQ j (by omega)) hsmall
      · rw [if_neg hsmall]
        have hlargeNext : eps < lpNorm (conjugateExponent p)
            (phaseTwoObs p eps M D x0 oracle (k + 1)).gradient :=
          lt_of_not_ge hsmall
        by_cases hguard : cocoPairHolds p M
            (phaseTwoObs p eps M D x0 oracle k)
            (phaseTwoObs p eps M D x0 oracle (k + 1))
        · rw [if_pos hguard]
          let GNext : VectorSeq d := fun i => if i = k + 1 then
                normalizedGradient M D (phaseTwoObs p eps M D x0 oracle (k + 1))
              else G i
          have hGNext : ∀ i ≤ k + 1, GNext i =
              (phaseTwoOracle p eps M D x0 oracle).gradient
                (dualQ p (horizon p eps M D)
                  (phaseTwoOracle p eps M D x0 oracle) i) := by
            intro i hi
            by_cases hieq : i = k + 1
            · subst i
              simp [GNext, normalizedGradient_phaseTwo]
            · simp [GNext, hieq, hG i (by omega)]
          have hrNext : dualR p (horizon p eps M D)
              (phaseTwoOracle p eps M D x0 oracle) k -
                weightedSum (k + 2)
                  (fun i => coeffB (horizon p eps M D)
                    (horizon p eps M D - i) (horizon p eps M D - 1 - k))
                  GNext =
              dualR p (horizon p eps M D)
                (phaseTwoOracle p eps M D x0 oracle) (k + 1) := by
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
            phaseTwoChecks_succ, List.append_assoc] using hrec
        · rw [if_neg hguard]
          have hm0 : 0 < k + 1 := by omega
          have hmn : k + 1 ≤ horizon p eps M D := by omega
          refine ⟨horizon p eps M D, k + 1, ?_⟩
          simpa [Program.eval, phaseTwoTrace_succ, allChecks, phaseTwoChecks_succ,
            List.append_assoc, Nat.add_sub_cancel] using
            FullShape.dualScale (p := p) (eps := eps) (M := M) (D := D)
              (x0 := x0) (oracle := oracle) (k + 1) hm0 hmn hP
              (by intro j hj; exact hQ j (by omega)) hlargeNext hguard
end V7.Stage3BelowTwoS3F
