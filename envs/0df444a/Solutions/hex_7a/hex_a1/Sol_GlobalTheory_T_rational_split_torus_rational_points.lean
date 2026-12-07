-- Prove2me | solution 1 for GlobalTheory.T.rational_split_torus_rational_points
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:51:07.464481+00:00
-- url     : https://prove2.me/submissions/9d08252b-d40b-45d7-9e15-d8f2c83c1c16

import Mathlib
import Definitions.hex_ba.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalSplitTorusRationalPoints
import Mathlib
import Definitions.hex_9f.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIdTorusEltOne
import Definitions.hex_5c.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalSplitTorusRationalPointsStatement
import Theorems.hex_c5.hex_db.Thm_GlobalTheory_IdTorus_mem_ratPts_of_isIdTorusElt
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map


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
    {J : Matrix (Fin n) (Fin n) E} {r : ℕ} {X Y : Matrix (Fin n) (Fin r) E}, IsCMExt F E σ → IsHermND σ J → IsWittFrame σ J X Y → ∀ (e : Fin r → Eˣ) {a : GAd σ J}, IsIdTorusElt σ J X Y (fun k => Units.map (inclR (F := F) (AF F)).toMonoidHom (e k)) a → a ∈ ratPts σ J := by
  first | exact @GlobalTheory.IdTorus.mem_ratPts_of_isIdTorusElt | exact GlobalTheory.IdTorus.mem_ratPts_of_isIdTorusElt | (intros; apply GlobalTheory.IdTorus.mem_ratPts_of_isIdTorusElt <;> assumption)
end _root_.GlobalTheory.T
