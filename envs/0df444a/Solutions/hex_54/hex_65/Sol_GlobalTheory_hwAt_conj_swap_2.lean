-- Prove2me | solution 2 for GlobalTheory.hwAt_conj_swap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:31:15.8633+00:00
-- url     : https://prove2.me/submissions/24303af6-dc3a-4750-a473-fd624c4fe81f

import Mathlib
import Definitions.hex_8f.hex_39.Def_Formalism_LocalToGlobal_GaloisLevelStructure_DefsAut
import Definitions.hex_4c.hex_ab.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_ConjugationSwap
import Definitions.hex_b8.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HighestWeightAtConjugateEmbeddingRevNeg
import Theorems.hex_6d.hex_ed.Thm_PI_UnitaryGroupMassFormula_HwConjInf_conjugation_swap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ (L : Type) [Field L] [NumberField L] [IsCMField L] (n : ℕ) (a : Formalism.L2.NG.AlgWt L n) (τ : L →+* ℂ) (lam' : Fin n → ℤ), a.HWAt (ComplexEmbedding.conjugate τ) lam' → a.HWAt τ (fun i => -lam' (Fin.rev i)) :=
  PI.UnitaryGroupMassFormula.HwConjInf.conjugation_swap
end GlobalTheory
