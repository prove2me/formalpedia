-- Prove2me | solution 2 for GlobalTheory.T.wachKernel_mem_frobeniusSpan_after_Q_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:17:00.776892+00:00
-- url     : https://prove2.me/submissions/904b5285-33ea-40cc-8627-82a62b8372bf

import Mathlib
import Definitions.hex_e4.hex_10.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachKernelMemFrobeniusSpanAfterQPow
import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_f8.hex_75.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachKernelMemFrobeniusSpanAfterQPowStatement
import Theorems.hex_9f.hex_0b.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_main
import Theorems.hex_6c.hex_75.Thm_CrisExtension_Bridge_CrisLoc_CrisExtensionLemmas_main
import Theorems.hex_62.hex_d7.Thm_GlobalTheory_ArtinSchreierWitt_main
import Theorems.hex_b9.hex_9b.Thm_GlobalTheory_Cyc_FontW_main
import Theorems.hex_3b.hex_8c.Thm_GlobalTheory_Cyc_TraceTilt_main
import Theorems.hex_11.hex_1a.Thm_GlobalTheory_DiscEval_main
import Theorems.hex_33.hex_c0.Thm_GlobalTheory_HWL_TensorWitt_main
import Theorems.hex_b7.hex_40.Thm_GlobalTheory_NL_IoXQ_main
import Theorems.hex_f9.hex_df.Thm_GlobalTheory_NL_PhiFlat_main
import Theorems.hex_5d.hex_bc.Thm_GlobalTheory_NL_PhiSpanKer_main
import Theorems.hex_d4.hex_d2.Thm_GlobalTheory_Per_AinfComplete_main
import Theorems.hex_7b.hex_ed.Thm_GlobalTheory_PermutationExistence_main
import Theorems.hex_50.hex_8c.Thm_MulPowEq_Bridge_CrisLoc_MulPowEqLemmas_main
import Theorems.hex_67.hex_26.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL), let W := (HW l).W K s LL h; ∀ (T₀ T₁ T₂ : Lt K LL) (ι : LatHom T₀.L T₁.L) (π : LatHom T₁.L T₂.L), IsCrys ((D.loc l).PD K) T₀.ρ → IsCrys ((D.loc l).PD K) T₁.ρ → IsCrys ((D.loc l).PD K) T₂.ρ → IsSESLat (Qp := ℚ_[l]) ι π → ∀ y ∈ (W.N T₁).comap ((W.map ι).restrictScalars (AA K LL)), ∃ k : ℕ, W.Q ^ k • y ∈ φspan W T₀ ((W.N T₁).comap ((W.map ι).restrictScalars (AA K LL))) := by
  first | exact @GlobalTheory.NL.PhiSpanKer.main | exact GlobalTheory.NL.PhiSpanKer.main | (intros; apply GlobalTheory.NL.PhiSpanKer.main <;> assumption)
end _root_.GlobalTheory.T
