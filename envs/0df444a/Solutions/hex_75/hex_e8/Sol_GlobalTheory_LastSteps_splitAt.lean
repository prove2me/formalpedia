-- Prove2me | solution 1 for GlobalTheory.LastSteps.splitAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T23:10:33.925292+00:00
-- url     : https://prove2.me/submissions/c348479a-fa14-4187-88ab-4ecb9934801f

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_RedPEqZeroOfDiv
import Definitions.hex_9b.hex_5c.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_FourierColumnIndicator
import Definitions.hex_2b.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemZmuOfPowPred
import Definitions.hex_e5.hex_91.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChainDataGuarded
import Definitions.hex_90.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ContinuousOfInvariant
import Definitions.hex_1b.hex_07.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LastTwoStepsGuarded
import Theorems.hex_12.hex_3b.Thm_GlobalTheory_LastSteps_good_omPhi
import Theorems.hex_49.hex_6c.Thm_GlobalTheory_LastSteps_cOf_pen
import Theorems.hex_3a.hex_5e.Thm_GlobalTheory_LastSteps_cOf_top
import Theorems.hex_2c.hex_ea.Thm_GlobalTheory_LastSteps_good_PsiAt
import Theorems.hex_4c.hex_36.Thm_GlobalTheory_LastSteps_exists_split
import Theorems.hex_99.hex_6f.Thm_GlobalTheory_LastSteps_fnModAt_iff
import Theorems.hex_59.hex_36.Thm_GlobalTheory_LastSteps_joinCol_add
import Theorems.hex_33.hex_85.Thm_GlobalTheory_LastSteps_joinCol_mem
import Theorems.hex_00.hex_8d.Thm_GlobalTheory_LastSteps_joinCol_restr
import Theorems.hex_f3.hex_ae.Thm_GlobalTheory_TopStep_qOf_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.TopStep GlobalTheory.IndefiniteRowSideFullHecke.FourierColumnIndicator
noncomputable section
open GlobalTheory GlobalTheory.LastSteps
variable {X : Fields} {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu))
namespace GlobalTheory.LastSteps
theorem _root_.solution {m2 : ℕ} (hm : R.m = m2 + 2) (P : rowSG Pr sel mu) (hP : P.1 ∈ Pr.vGs) {hal : AutY X R m2}
    (hh : hal ∈ stabL X.E _ (lamYat (Pr := Pr) (R := R) m2 P.1)) : SplitAt Ch sel mu cst m2 P hal := by
  have h := good_omPhi Ch sel mu cst hm P hP hh
  have hq : (qOf P.1 : X.E) ≠ 0 := qOf_ne_zero
  refine ⟨fun x => by rw [PsiAt, joinCol_restr (cOf_pen hm) (cOf_top hm)], ?_⟩
  obtain ⟨ι, _, a, f, hf, hs⟩ := exists_split (P := P.1) (PsiAt Ch sel mu cst m2 P hal)
    (fun x y hx => ((joinCol_mem (cOf_pen hm) (cOf_top hm) _ _).1 (h.1 _ hx)).2) fun x y z hz => by
      have := h.2.1 (joinCol x y) (joinCol 0 ((qOf P.1 : X.E)⁻¹ • z)) ((joinCol_mem (cOf_pen hm) (cOf_top hm) _ _).2
        ⟨fun _ _ => zero_mem _, by rwa [smul_inv_smul₀ hq]⟩)
      rw [← joinCol_add, smul_zero, add_zero, smul_inv_smul₀ hq] at this
      exact this
  exact ⟨ι, inferInstance, fun i x₀ => PsiAt Ch sel mu cst m2 P hal x₀ (a i), f,
    fun i => (fnModAt_iff _ _ _).2 (good_PsiAt Ch sel mu cst hm P hP hh _), hf, hs⟩
end GlobalTheory.LastSteps
