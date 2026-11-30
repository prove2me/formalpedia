-- Prove2me | solution 1 for GlobalTheory.Published.LanglandsSumTests.jhMult_parInd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:16:56.945272+00:00
-- url     : https://prove2.me/submissions/fd3f2fa5-142d-4c04-ab55-9377d9320179

import Mathlib
import Definitions.hex_db.hex_77.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LanglandsSumMultiplicityOne_ba179bc8104ed7c4
import Definitions.hex_ec.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivProdIrrZero
import Definitions.hex_cb.hex_40.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__NonemptyEquivParIndZero_c8508f005ecf5534
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_6b.hex_9c.Thm_GlobalTheory_JHMult_jhMult_exact
import Theorems.hex_3c.hex_b2.Thm_GlobalTheory_JHMult_jhMult_ne_zero_iff
import Theorems.hex_98.hex_1c.Thm_GlobalTheory_LocGL_ProjLine_exists_line
import Theorems.hex_1e.hex_ba.Thm_GlobalTheory_LocGL_ProjLine_isCosocle_quot
import Theorems.hex_0e.hex_6c.Thm_GlobalTheory_SmGL_InductionContragredient_nonempty_equiv
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_d4.hex_f7.Thm_GlobalTheory_SmGL_isIrreducible_ofChar
import Theorems.hex_9f.hex_07.Thm_GlobalTheory_SmGL_jhMult_self


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.LocGL.ProjLine Matrix
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.LanglandsSumTests
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {χ : kˣ →* ℂˣ}
namespace GlobalTheory.Published.LanglandsSumTests
theorem _root_.solution {η : kˣ →* ℂˣ} (hη : IsSmoothChar η) :
    jhMult (detRep (Fin 2) η) (parInd pts (ofChar (detLevi pts η))) = 1 ∧
      ¬ (parInd pts (ofChar (detLevi pts η))).IsIrreducible := by
  classical
  obtain ⟨V, _, _, π, f, ⟨φ⟩, hf, h0, h, h1⟩ := exists_line hη
  have hi : (detRep (Fin 2) η).IsIrreducible := isIrreducible_ofChar _
  refine ⟨?_, fun H => ?_⟩
  · rw [← jhMult_congr_right _ φ, JHMult.jhMult_exact f (quotMk f.range) hi hf
      f.range.toSubmodule.mkQ_surjective (fun u => (Submodule.Quotient.mk_eq_zero _).2 ⟨u, rfl⟩)
      (fun v hv => (Submodule.Quotient.mk_eq_zero _).1 hv), jhMult_self hi]
    have : jhMult (detRep (Fin 2) η) (quot f.range) = 0 := by
      by_contra hne
      obtain ⟨e⟩ := (JHMult.jhMult_ne_zero_iff.1 hne).nonempty_equiv hi (isCosocle_quot h0 h).1
      exact h1.false e.toLinearEquiv
    rw [this, add_zero]
  · have H' : π.IsIrreducible := GlobalTheory.Parabolic.isIrreducible_of_equiv φ.symm H
    rcases eq_bot_or_eq_top f.range with e | e
    · exact (isAtom_range hi f hf).1 e
    · exact h0 e
end GlobalTheory.Published.LanglandsSumTests
