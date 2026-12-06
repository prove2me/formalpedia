-- Prove2me | solution 1 for GlobalTheory.T.split_element_is_torus_element
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:10:54.886029+00:00
-- url     : https://prove2.me/submissions/1d158660-2024-4803-8ea1-23711deed570

import Mathlib
import Definitions.hex_3d.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitElementIsTorusElement
import Mathlib
import Definitions.hex_9f.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIdTorusEltOne
import Definitions.hex_cc.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitElementIsTorusElementStatement
import Theorems.hex_f9.hex_de.Thm_GlobalTheory_IdTorus_isIdTorusElt_of_isSplitElt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.StdPar GlobalTheory.IdTorus
open GlobalTheory.Doubling (absE conjUnit)
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
    {J : Matrix (Fin n) (Fin n) E} {r : ℕ} {X Y : Matrix (Fin n) (Fin r) E}, IsCMExt F E σ → IsHermND σ J → IsWittFrame σ J X Y → ∀ (S : Finset (Fin r)) (u : Fin r → ℝ) {a : GAd σ J}, IsSplitElt σ J X Y S u a → IsIdTorusElt σ J X Y (fun k => archUnit F E (stepSum S u k)) a := by
  first | exact @GlobalTheory.IdTorus.isIdTorusElt_of_isSplitElt | exact GlobalTheory.IdTorus.isIdTorusElt_of_isSplitElt | (intros; apply GlobalTheory.IdTorus.isIdTorusElt_of_isSplitElt <;> assumption)
end _root_.GlobalTheory.T
