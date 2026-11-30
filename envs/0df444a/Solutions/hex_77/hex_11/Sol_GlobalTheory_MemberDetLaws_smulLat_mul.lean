-- Prove2me | solution 1 for GlobalTheory.MemberDetLaws.smulLat_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T02:52:39.649125+00:00
-- url     : https://prove2.me/submissions/a1807539-15b0-479b-9625-bb26df4f44b9

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_18.hex_18.Def_Formalism_LocalToGlobal_Divisibility_Tuples
import Definitions.hex_9b.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryLatticeStabilizerDetRoot
import Definitions.hex_92.hex_27.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PowEqOneOfUnitary

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.L2.DIV
open GlobalTheory GlobalTheory.MemberDetLaws
namespace GlobalTheory.MemberDetLaws
theorem _root_.solution {E : Type} [Field E] [NumberField E] [StarRing E] {N : ℕ}
    (g h : Matrix (Fin N) (Fin N) E) (L : Submodule (𝓞 E) (Fin N → E)) :
    SDLat.smulLat (g * h) L = SDLat.smulLat g (SDLat.smulLat h L) := by
  unfold SDLat.smulLat
  rw [Matrix.toLin'_mul, ← Submodule.map_comp]
  rfl
end GlobalTheory.MemberDetLaws
