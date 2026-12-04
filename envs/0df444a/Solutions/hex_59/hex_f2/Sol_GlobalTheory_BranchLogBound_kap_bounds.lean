-- Prove2me | solution 1 for GlobalTheory.BranchLogBound.kap_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T02:11:07.641503+00:00
-- url     : https://prove2.me/submissions/66e25d51-ed70-4a16-b345-ba2cf492fbac

import Mathlib
import Definitions.hex_f6.hex_83.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FactorBounds
import Definitions.hex_fd.hex_ab.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeightedNormSquareRows
import Definitions.hex_cb.hex_ba.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_OrthogonalNormSquareSum
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_e8.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrthNormLogBoundIffOrthBound
import Definitions.hex_1f.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BranchingListCharacterProduct
import Definitions.hex_99.hex_15.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InitMinorNeZeroOfStrictMono
import Definitions.hex_29.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrthNormLogBound
import Theorems.hex_2b.hex_68.Thm_GlobalTheory_BranchLogBound_interlace_N
import Theorems.hex_5e.hex_37.Thm_GlobalTheory_BranchLogBound_xiBr_eq
import Theorems.hex_e4.hex_8f.Thm_GlobalTheory_BranchLogBound_extremal_eq
import Theorems.hex_d2.hex_6d.Thm_GlobalTheory_BranchLogBound_fockF_map
import Theorems.hex_a4.hex_6e.Thm_GlobalTheory_BranchLogBound_map_xiB
import Theorems.hex_be.hex_f6.Thm_Formalism_BranchingDeterminantCap_xiNorm
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_0b.hex_ab.Thm_Formalism_GradedWeylDivisibility_fockPos
import Theorems.hex_b5.hex_5b.Thm_Formalism_GradedWeylDivisibility_hwNe
import Theorems.hex_f8.hex_a4.Thm_Formalism_GradedWeylDivisibility_lclosedeq_hw_map
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_92.hex_84.Thm_GlobalTheory_BrCompare_fockB_incl
import Theorems.hex_7a.hex_94.Thm_GlobalTheory_Branching_xiB_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility Formalism.BranchingDeterminantCap Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col GlobalTheory.BrCompare GlobalTheory.BrCompare.Shift
noncomputable section
open GlobalTheory GlobalTheory.BranchLogBound
variable {n : ℕ} {lam : DomWeight (n + 1)} {sg : DomWeight n}
namespace GlobalTheory.BranchLogBound
theorem _root_.solution (h : Br.Interlace rfl lam sg) :
    0 < Br.kapBr ℝ rfl lam sg ∧ Br.kapBr ℝ rfl lam sg ≤ weylProd (lamZ (lamN lam)) := by
  have h1 := xiNorm n (lamN lam) (sgN lam sg) (interlace_N h)
  have h2 := (fockPos _ _ (GlobalTheory.Branching.xiB_ne_zero (lamN lam) (sgN lam sg))).1
  have h3 := (fockPos _ _ (hwNe ℂ (n + 1) n (Nat.le_succ n) (lamN lam))).1
  have e : hw ℂ (Nat.le_succ n) (lamN lam) = map (algebraMap ℝ ℂ) (hw ℝ (Nat.le_succ n) (lamN lam)) :=
    (lclosedeq_hw_map _ _ _).symm
  rw [← map_xiB, fockF_map] at h1 h2
  rw [e, fockF_map] at h1 h3
  unfold Br.kapBr
  rw [xiBr_eq h, extremal_eq, fockB_incl, fockB_incl]
  exact ⟨div_pos h2 h3, (div_le_iff₀ h3).2 h1⟩
end GlobalTheory.BranchLogBound
