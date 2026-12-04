-- Prove2me | solution 1 for GlobalTheory.FrobEmb.phiPow_one_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T05:49:06.230576+00:00
-- url     : https://prove2.me/submissions/e8312f28-e0b1-4958-aaa4-e9471aa9e9fe

import Mathlib
import Definitions.hex_33.hex_a2.Def_Formalism_SharpRestriction_Divisibility_WeightThresholdDefs
import Definitions.hex_96.hex_a8.Def_Formalism_LocalToGlobal_LatticeGeometry_CmTypeMeetsConjugatePair
import Definitions.hex_d4.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPlTieOfInertCore
import Definitions.hex_5f.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusPowerEmbedding
import Theorems.hex_5d.hex_00.Thm_GlobalTheory_FrobEmb_frobenius_comp
import Theorems.hex_20.hex_03.Thm_GlobalTheory_FrobEmb_isArithFrobAt_frobG

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IsLocalRing Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.DegreeFormula
set_option linter.style.haveILetI false
open GlobalTheory GlobalTheory.FrobEmb
namespace GlobalTheory.FrobEmb
theorem _root_.solution : ∀ (D : D7) (p : ℕ) [Fact p.Prime], UnramE D p → ∀ τ : Emb D p,
    phiPow D 1 τ = τ.comp (D.host.sigmaOf (frobG D p) : D.host.E →+* D.host.E) := by
  intro D p hp hu τ
  refine RingHom.ext fun x => ?_
  unfold phiPow
  rw [pow_one]
  exact frobenius_comp D.host.E p _ hu _ (fun P _ _ => isArithFrobAt_frobG D p hp.out P) τ x
end GlobalTheory.FrobEmb
