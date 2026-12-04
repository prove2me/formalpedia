-- Prove2me | solution 1 for GlobalTheory.T.wachEtaleModule_frobenius_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T17:15:49.379835+00:00
-- url     : https://prove2.me/submissions/51d25086-60a0-4bbc-81e7-41fb1ff47a2b

import Mathlib
import Definitions.hex_89.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachEtaleModuleFrobeniusBasis
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_1e.hex_78.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachEtaleModuleFrobeniusBasisStatement
import Theorems.hex_ac.hex_89.Thm_GlobalTheory_EtaleFrob_phi_basis


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL), let W := (HW l).W K s LL h; ∀ T : LocLat ↥(GK K) ℚ_[l] ↥LL.1 ↥(OL LL), ∃ (r : ℕ) (b b' : Module.Basis (Fin r) W.EE (W.DD T)), ∀ j, b' j = W.φD T (b j) := by
  first | exact @GlobalTheory.EtaleFrob.phi_basis | exact GlobalTheory.EtaleFrob.phi_basis | (intros; apply GlobalTheory.EtaleFrob.phi_basis <;> assumption)
end _root_.GlobalTheory.T
