-- Prove2me | solution 1 for O3.anchorPrefixMethod_runAnchor_of_anchorSuffix
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:52:52.018852+00:00
-- url     : https://prove2.me/submissions/c9e14413-148f-4d40-ab31-212a6e04f550

import Definitions.hex_7c.hex_73.Def_O3_Stage3Anchor
import Definitions.hex_f1.hex_b7.Def_O3_Stage12AAnchorMachine
import Theorems.hex_f1.hex_e9.Thm_O3_anchorPrefixMethod_runFuel_anchoring_succ
import Theorems.hex_22.hex_06.Thm_O3_anchorPrefixMethod_runFuel_accepted_succ
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
attribute [local simp] O3.Stage2RouteD.dualityMap_zero
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right



set_option autoImplicit true
open O3
namespace O3
theorem _root_.solution (oracle : PairOracle d)
    (input : MethodInput d) (f0 : ℝ) (g0 : Vec d) (G : ℝ) :
    ∀ {fuel epoch : ℕ} {history pre : OracleTrace d} {result : RunResult d},
      (anchorPrefixMethod d).runFuel oracle (fuel + 1)
          (.anchoring input f0 g0 G epoch) (pre ++ history) = some result →
      ∃ ar : AnchorResult d,
        runAnchor oracle (anchorPrefixConfig input f0 g0 G)
            fuel epoch history = some ar ∧
        result =
          { returned := ar.acceptedPoint
            queries := pre ++ ar.observations } := by
  intro fuel
  induction fuel with
  | zero =>
      intro epoch history pre result hrun
      simp [FirstOrderMethod.runFuel, anchorPrefixMethod,
        anchorPrefixAction] at hrun
  | succ fuel ih =>
      intro epoch history pre result hrun
      let cfg := anchorPrefixConfig input f0 g0 G
      let D := anchorRadius cfg.G cfg.M₀ epoch
      let y := anchorProbePoint cfg.q cfg.x₀ cfg.g₀ cfg.G cfg.M₀ epoch
      by_cases hpass : oracle.value y ≤ cfg.f₀ - cfg.G * D / 2
      · dsimp only [cfg, D, y] at hpass
        rw [show fuel.succ + 1 = (fuel + 1) + 1 by omega,
          anchorPrefixMethod_runFuel_anchoring_succ] at hrun
        simp only [hpass, ↓reduceIte] at hrun
        rw [anchorPrefixMethod_runFuel_accepted_succ] at hrun
        injection hrun with hmethod
        let ar : AnchorResult d :=
          { epoch := epoch
            acceptedScale := anchorScale input.M0 epoch
            acceptedRadius := D
            acceptedPoint := y
            observations := history ++ [oracle.observe y] }
        refine ⟨ar, ?_, ?_⟩
        · rw [runAnchor]
          simp only [hpass, ↓reduceIte]
          rfl
        · rw [← hmethod]
          simp [ar, cfg, y, anchorPrefixConfig, List.append_assoc]
      · dsimp only [cfg, D, y] at hpass
        have htail :
            (anchorPrefixMethod d).runFuel oracle (fuel + 1)
                (.anchoring input f0 g0 G (epoch + 1))
                (pre ++ (history ++ [oracle.observe y])) = some result := by
          rw [show fuel.succ + 1 = (fuel + 1) + 1 by omega,
            anchorPrefixMethod_runFuel_anchoring_succ] at hrun
          simp only [hpass, ↓reduceIte] at hrun
          simpa [List.append_assoc] using hrun
        obtain ⟨ar, har, hresult⟩ := ih htail
        refine ⟨ar, ?_, hresult⟩
        rw [runAnchor]
        simp only [hpass, ↓reduceIte]
        simpa [cfg, y] using har
end O3
