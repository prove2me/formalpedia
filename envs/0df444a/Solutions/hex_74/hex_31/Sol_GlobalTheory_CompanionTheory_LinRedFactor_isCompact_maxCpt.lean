-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LinRedFactor.isCompact_maxCpt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T23:58:14.630025+00:00
-- url     : https://prove2.me/submissions/bf58cfca-b007-44a9-a0d8-37383578c3e4

import Mathlib
import Definitions.hex_40.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAdmOnOfFiniteDimensional
import Definitions.hex_97.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CartanLocalToGlobal
import Theorems.hex_98.hex_af.Thm_GlobalTheory_CompanionTheory_LinRedFactor_isCompact_unitary_fin
import Theorems.hex_e6.hex_df.Thm_GlobalTheory_CompanionTheory_LinRedFactor_unitary_mul_star

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Topology Filter
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LinRedFactor
open GlobalTheory.LinRed
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.LinRedFactor
theorem _root_.solution {G : Set (Matrix (Fin n) (Fin n) ℂ)} (hG : IsLinRed G) :
    IsCompact (maxCpt G) := by
  refine isCompact_unitary_fin.of_isClosed_subset ?_ Set.inter_subset_right
  refine isClosed_of_closure_subset fun x hx => ?_
  have hxU : x ∈ (Matrix.unitaryGroup (Fin n) ℂ : Set (Matrix (Fin n) (Fin n) ℂ)) :=
    closure_minimal Set.inter_subset_right isCompact_unitary_fin.isClosed hx
  exact ⟨hG.closed x (IsUnit.of_mul_eq_one _ (unitary_mul_star hxU))
    (closure_mono Set.inter_subset_left hx), hxU⟩
end GlobalTheory.CompanionTheory.LinRedFactor
