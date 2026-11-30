-- Prove2me | solution 1 for V7.Stage8Main.euclideanTrialFor_spec
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:22:52.196262+00:00
-- url     : https://prove2.me/submissions/34fa6731-bd91-45a7-b3fc-25ad589025b3

import Definitions.hex_43.hex_d5.Def_V7_Proofs_Stage1E03_Proof
import Definitions.hex_b8.hex_99.Def_V7_Proofs_Stage3BelowTwoS3F_Proof
import Definitions.hex_ac.hex_c5.Def_V7_Proofs_Stage4AboveTwoFinalTrial_Proof
import Definitions.hex_ab.hex_5b.Def_V7_Proofs_Stage2Resume_Closure
import Definitions.hex_78.hex_36.Def_V7_Proofs_Stage8Main_LocalDispatch

set_option autoImplicit true
open V7 V7.Stage8Main
namespace V7.Stage8Main
theorem _root_.solution (eps M D : ℝ)
    (heps : 0 < eps) (hM : 0 < M) (hD : 0 < D)
    (x0 : Point d) (cached : CachedPair d) :
    euclideanM eps M D heps hM hD x0 cached =
        Nat.ceil (2 * Real.sqrt (M * D / eps)) ∧
      euclideanN eps M D heps hM hD x0 cached =
        euclideanM eps M D heps hM hD x0 cached ∧
      ∀ inst : PositiveInstance 2 d x0,
      cached.observation = inst.oracle.observe x0 →
      eps < lpNorm 2 (inst.oracle.gradient x0) →
      D ≥ lpNorm 2 (inst.oracle.gradient x0) / M →
      ∃ (report : TrialReport d)
        (phaseA : EuclideanGapData d
          (euclideanM eps M D heps hM hD x0 cached))
        (phaseB : OGMGData d
          (euclideanN eps M D heps hM hD x0 cached)),
        (euclideanTrialFor eps M D heps hM hD x0 cached).Executes
          M D cached inst.oracle report ∧
        TrialCertificate eps 2 M D inst.L inst.R cached inst.oracle report ∧
        EuclideanTrialOperationalContract x0 M D inst report phaseA phaseB ∧
        report.calls ≤
          2 * euclideanM eps M D heps hM hD x0 cached +
            euclideanN eps M D heps hM hD x0 cached + 1 ∧
        (report.calls : ℝ) ≤ euclideanConstant * Real.sqrt (M * D / eps) :=
  ⟨(Classical.choose_spec
      (euclideanTrial_exists eps M D heps hM hD x0 cached)).choose_spec.choose_spec.1,
    (Classical.choose_spec
      (euclideanTrial_exists eps M D heps hM hD x0 cached)).choose_spec.choose_spec.2.1,
    (Classical.choose_spec
      (euclideanTrial_exists eps M D heps hM hD x0 cached)).choose_spec.choose_spec.2.2⟩
end V7.Stage8Main
