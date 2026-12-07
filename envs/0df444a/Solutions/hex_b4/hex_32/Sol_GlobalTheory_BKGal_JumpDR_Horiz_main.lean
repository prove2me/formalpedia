-- Prove2me | solution 1 for GlobalTheory.BKGal.JumpDR.Horiz.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T11:35:55.656601+00:00
-- url     : https://prove2.me/submissions/ba7afa26-9935-4a7c-a225-925091663877

import Mathlib
import Definitions.hex_37.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EzpowMulEzpowNeg
import Definitions.hex_33.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsHorizontalVectorOfBreuilKisinJump
import Theorems.hex_16.hex_32.Thm_GlobalTheory_BKGal_JumpDR_Horiz_grading
import Theorems.hex_fa.hex_e8.Thm_GlobalTheory_BKGal_JumpDR_Horiz_not_next
import Theorems.hex_89.hex_9a.Thm_GlobalTheory_BKGal_JumpDR_Horiz_exists_of_mem_jumps
import Theorems.hex_ec.hex_76.Thm_GlobalTheory_BKGal_JumpDR_Horiz_hatTot_eq_hsum
import Theorems.hex_43.hex_65.Thm_GlobalTheory_BKGal_JumpDR_Horiz_inEhat_hatTot
import Theorems.hex_02.hex_04.Thm_GlobalTheory_BKGal_JumpDR_Horiz_xiExt_symm_mem
import Theorems.hex_10.hex_ec.Thm_GlobalTheory_BKGal_JumpDR_Horiz_xiVec_mem_MMl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries Matrix GlobalTheory.BK GlobalTheory.BKGal.JumpDR
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
open GlobalTheory GlobalTheory.BKGal GlobalTheory.BKGal.JumpDR GlobalTheory.BKGal.JumpDR.Horiz
namespace GlobalTheory.BKGal.JumpDR.Horiz
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (a e : ℕ) [NeZero a] [NeZero e] (LL : FinExt l) [HasUnr a LL] [TameDescentExponentData ↥LL.1 l e a], l ≠ 2 → ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (P : PhiMod ↥(OL LL) ↥LL.1 l e a ι), (∀ m ∈ P.M, P.EN m ∈ P.Man) → ∀ i ∈ P.jumps, ∃ (n : ℕ) (d : Fin n → P.D) (c : Fin n → ZMod a → AdjoinRoot (Polynomial.X ^ e + Polynomial.C (l : ↥LL.1))), (∀ k, P.xi (d k) ∈ P.MMl) ∧ GlobalTheory.BKGal.JumpDR.InEhat ↥(OL LL) ↥LL.1 l e i (GlobalTheory.BKGal.JumpDR.hsum P (fun k => GlobalTheory.BKGal.JumpDR.kLift ↥(OL LL) (c k)) (fun k => P.xi (d k))) ∧ ¬ GlobalTheory.BKGal.JumpDR.InEhat ↥(OL LL) ↥LL.1 l e (i + 1) (GlobalTheory.BKGal.JumpDR.hsum P (fun k => GlobalTheory.BKGal.JumpDR.kLift ↥(OL LL) (c k)) (fun k => P.xi (d k))) := by
  intro l _ a e _ _ LL _ _ _ ι _ _ P hP i hi
  obtain ⟨y, hyL, hyM, hy⟩ := exists_of_mem_jumps P hi
  refine ⟨Fintype.card ι, fun k => dvec _ a (idx ι k),
    fun k τ => cterm _ _ l e (coordHat P y k τ), fun k => xiVec_mem_MMl P k, ?_, ?_⟩
  · have h1 := inEhat_hatTot P hyM
    rw [hatTot_eq_hsum P (xiExt_symm_mem P hyL)] at h1
    exact grading P hP i _ h1
  · exact fun h => hy (not_next P i hyL h)
end GlobalTheory.BKGal.JumpDR.Horiz
