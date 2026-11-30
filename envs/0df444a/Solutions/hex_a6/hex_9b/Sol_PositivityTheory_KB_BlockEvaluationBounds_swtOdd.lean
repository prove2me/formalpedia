-- Prove2me | solution 1 for PositivityTheory.KB.BlockEvaluationBounds.swtOdd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:21:06.848565+00:00
-- url     : https://prove2.me/submissions/dd9e2a96-c82c-4ff6-bf71-b6acfa5d6f5f

import Definitions.hex_e5.hex_1c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_SinvOfSwt
import Definitions.hex_8b.hex_38.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_OddWeightCycles_WOneOdd
import Definitions.hex_56.hex_ad.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_SBStarOdd
import Definitions.hex_10.hex_66.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_OddWeightCycles_AevApply
import Theorems.hex_4a.hex_04.Thm_PositivityTheory_KB_BlockEvaluationBounds_Aev_apply
import Theorems.hex_46.hex_04.Thm_PositivityTheory_KB_BlockEvaluationBounds_Aev_bd
import Theorems.hex_4b.hex_56.Thm_PositivityTheory_KB_BlockEvaluationBounds_Aev_stab
import Theorems.hex_b0.hex_75.Thm_PositivityTheory_KB_BlockEvaluationBounds_Aev_blk
import Theorems.hex_1d.hex_73.Thm_PositivityTheory_KB_BlockEvaluationBounds_Aev_comb
import Theorems.hex_eb.hex_d9.Thm_PositivityTheory_KB_BlockInvariants_ev_sum
import Theorems.hex_e9.hex_1a.Thm_PositivityTheory_KB_BlockInvariants_ext_sum
import Theorems.hex_ed.hex_d3.Thm_PositivityTheory_KB_BlockInvariants_ext_uniq
import Theorems.hex_41.hex_8e.Thm_PositivityTheory_KB_BlockInvariants_fInv_ext
import Theorems.hex_7c.hex_85.Thm_PositivityTheory_KB_BlockInvariants_intP_congr
import Theorems.hex_c4.hex_76.Thm_PositivityTheory_KB_BlockInvariants_intP_sum
import Theorems.hex_7e.hex_5b.Thm_PositivityTheory_KB_BlockInvariants_uInv_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.BlockEvaluationBounds
open BlockInvariants
variable {L : Type} [Field L] [NumberField L]
namespace PositivityTheory.KB.BlockEvaluationBounds
theorem _root_.solution (hE : SEv) (hS : SStokes) (hF : FFT) (hG : AGood) (hWP : WPad) (hWB : WBlk) (hWI : WInv)
    (hWC : WCyc) (hTS : TStab) (hTB : TBlk) (hPS : PStab) (hPB : PBlk) (hWO : WOneOdd) (hR : WRot) :
    SWtOdd := by
  intro L _ _ k hk
  classical
  have hodd : Odd (k + 1) := hk.add_one
  have hpos : 0 < k + 1 := Nat.succ_pos k
  have hrot : ncyc (finRotate (k + 1)) = 1 := hR (k + 1) hpos
  refine ⟨fun w n => Aev n ((finRotate (k + 1), fun _ => w, false) : Pat L (k + 1)) +
    Aev n ((finRotate (k + 1), fun _ => w, true) : Pat L (k + 1)), ?_, ?_⟩
  · intro w
    refine ⟨?_, ?_, ?_⟩
    · intro n z hz
      simp only [LinearMap.add_apply]
      rw [Aev_bd hE hS hG hWI _ z hz, Aev_bd hE hS hG hWI _ z hz, add_zero]
    · intro n n' h z _
      simp only [LinearMap.add_apply]
      rw [Aev_stab hWP hWI hTS hPS h, Aev_stab hWP hWI hTS hPS h]
    · intro d n z _ _
      simp only [LinearMap.add_apply]
      rw [Aev_blk hWB hWI hTB hPB, Aev_blk hWB hWI hTB hPB]
      simp only [hrot, pow_one]
      ring
  · intro N ω hω
    obtain ⟨c, hc⟩ := hF L N (k + 1) _ (uInv_of hω)
    have hone : ∀ x : Pat L (k + 1), ncyc x.1 = 1 → ∃ (r : ℝ) (w : InfinitePlace L),
        AT (N := N) x = r • (AT (N := N) ((finRotate (k + 1), fun _ => w, false) : Pat L (k + 1)) +
          AT (N := N) ((finRotate (k + 1), fun _ => w, true) : Pat L (k + 1))) :=
      fun x hx => hWO L N (k + 1) x hodd hx
    choose! rx wx hrw using hone
    refine ⟨fun w => ∑ x, if ncyc x.1 = 1 ∧ wx x = w then c x * rx x else 0,
      fun j n => ∑ x, (if ncyc x.1 = j then c x else 0) • Aev n x, ?_, ?_⟩
    · intro j _
      refine ⟨?_, ?_, ?_⟩
      · intro n z hz
        simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
        exact Finset.sum_eq_zero fun x _ => by rw [Aev_bd hE hS hG hWI x z hz, mul_zero]
      · intro n n' h z _
        simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
        exact Finset.sum_congr rfl fun x _ => by rw [Aev_stab hWP hWI hTS hPS h]
      · intro d n z _ _
        simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Aev_blk hWB hWI hTB hPB]
        split_ifs with hj
        · rw [hj]
          ring
        · simp
    · intro z _
      have hcont : ∀ x : Pat L (k + 1), ContinuousOn (ext (AT (N := N) x)) (Pos L N) :=
        fun x => (hG hS L N (k + 1) _ (fInv_ext (hWI L N (k + 1) x))).1
      have h1 : intP ω = fun p => ∑ x, c x * intP (ext (AT (N := N) x)) p := by
        rw [← intP_sum c _ hcont]
        apply intP_congr
        intro p hp
        rw [ext_uniq hω hp, hc, ext_sum]
      have e1 : ∀ x : Pat L (k + 1), (∑ w, (if ncyc x.1 = 1 ∧ wx x = w then c x * rx x else 0) *
          (Aev N ((finRotate (k + 1), fun _ => w, false) : Pat L (k + 1)) z +
            Aev N ((finRotate (k + 1), fun _ => w, true) : Pat L (k + 1)) z)) =
          if ncyc x.1 = 1 then c x * Aev N x z else 0 := by
        intro x
        by_cases h : ncyc x.1 = 1
        · simp only [h, true_and, if_true, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ]
          rw [Aev_comb hS hG hWI _ _ _ _ (hrw x h) z]
          ring
        · simp [h]
      have e2 : ∀ x : Pat L (k + 1), (∑ j ∈ Finset.Icc 2 (k + 1),
          (if ncyc x.1 = j then c x else 0) * Aev N x z) =
          if ncyc x.1 = 1 then 0 else c x * Aev N x z := by
        intro x
        have hb := hWC (k + 1) x.1 hpos
        simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_Icc]
        split_ifs with h1 h2 h2
        · omega
        · rfl
        · rfl
        · omega
      rw [h1, ev_sum]
      simp only [← Aev_apply, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
        smul_eq_mul, Finset.sum_mul]
      rw [Finset.sum_comm (s := (Finset.univ : Finset (InfinitePlace L))),
        Finset.sum_comm (s := Finset.Icc 2 (k + 1)), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [e1 x, e2 x]
      split_ifs <;> ring
end PositivityTheory.KB.BlockEvaluationBounds
