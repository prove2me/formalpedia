-- Prove2me | solution 1 for GlobalTheory.FlagBasis.GramLift.middle
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T00:57:21.800133+00:00
-- url     : https://prove2.me/submissions/3397f06d-2933-4bc9-a732-154a2523eb45

import Mathlib
import Definitions.hex_3b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagLevelCharacterEqPsiDivN
import Definitions.hex_2e.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagBasisLiftGramSignedPermutation
import Theorems.hex_48.hex_4a.Thm_GlobalTheory_FlagBasis_GramLift_Z_of_eq
import Theorems.hex_2a.hex_e1.Thm_GlobalTheory_FlagBasis_GramLift_Z_symm_sub
import Theorems.hex_ac.hex_82.Thm_Formalism_L2_SG_Pf_unitaryCongruence_Z_sub
import Theorems.hex_7d.hex_d6.Thm_Formalism_L2_SG_Pf_unitaryCongruence_hA_add_left
import Theorems.hex_d9.hex_34.Thm_Formalism_L2_SG_Pf_unitaryCongruence_hA_smul_left
import Theorems.hex_4a.hex_97.Thm_Formalism_L2_SG_Pf_unitaryCongruence_sigA_sigA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.DIV GlobalTheory.FlagBasis
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.FlagBasis GlobalTheory.FlagBasis.GramLift
open Formalism.L2.SG.Pf.unitaryCongruence
variable (I : AutInst) (g : ℕ)
namespace GlobalTheory.FlagBasis.GramLift
theorem _root_.solution {k : ℕ} {bw bwd : Fin k → VA I} {ew : (I.E ⊗[I.F] Formalism.MainNotions.S.Af I.F)} (horth : ew * sigA I ew = 0)
    (hbw : ∀ i, bw i = ew • bw i) (hbwd : ∀ i, bwd i = sigA I ew • bwd i)
    (hdual : ∀ i j, ZMod' I g (hA I (bwd i) (bw j) - if i = j then ew else 0))
    (hsum : ZMod' I g (1 - ew - sigA I ew)) (l m : Fin k) :
    ZMod' I g (hA I (bw l + bwd l.rev) (bw m + bwd m.rev) - if m = l.rev then 1 else 0) := by
  have hbb : hA I (bw l) (bw m) = 0 := by
    calc hA I (bw l) (bw m) = hA I (ew • bw l) (ew • bw m) := by rw [← hbw l, ← hbw m]
      _ = (ew * sigA I ew) * hA I (bw l) (bw m) := by rw [hA_smul_left, hA_smul_right]; ring
      _ = 0 := by rw [horth, zero_mul]
  have hdd : hA I (bwd l.rev) (bwd m.rev) = 0 := by
    calc hA I (bwd l.rev) (bwd m.rev) = hA I (sigA I ew • bwd l.rev) (sigA I ew • bwd m.rev) := by
          rw [← hbwd l.rev, ← hbwd m.rev]
      _ = (ew * sigA I ew) * hA I (bwd l.rev) (bwd m.rev) := by
          rw [hA_smul_left, hA_smul_right, sigA_sigA]; ring
      _ = 0 := by rw [horth, zero_mul]
  have h3 := hdual l.rev m
  have h4 := Z_symm_sub I g (hdual m.rev l)
  rw [hA_add_left, hA_add_right, hA_add_right, hbb, hdd]
  by_cases hml : m = l.rev
  · rw [if_pos hml.symm] at h3
    rw [if_pos (by rw [hml, Fin.rev_rev])] at h4
    rw [if_pos hml]
    exact Z_of_eq I g (by ring) (Z_sub I g (Z_add I g h3 h4) hsum)
  · rw [if_neg (fun h => hml h.symm)] at h3
    rw [if_neg (fun h => hml (by rw [← h, Fin.rev_rev])), map_zero] at h4
    rw [if_neg hml]
    exact Z_of_eq I g (by ring) (Z_add I g h3 h4)
end GlobalTheory.FlagBasis.GramLift
