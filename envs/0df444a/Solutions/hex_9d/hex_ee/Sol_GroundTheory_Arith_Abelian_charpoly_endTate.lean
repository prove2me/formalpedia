-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.charpoly_endTate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:08:33.730536+00:00
-- url     : https://prove2.me/submissions/28f71472-1202-47a9-91ba-56415013c62a

import Mathlib
import Definitions.hex_83.hex_96.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualQuadratic
import Definitions.hex_a6.hex_7b.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_WeilPairingTate
import Definitions.hex_98.hex_0a.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_TateCharpoly
import Theorems.hex_85.hex_d1.Thm_GroundTheory_Arith_Abelian_det_endTate
import Theorems.hex_61.hex_a6.Thm_GroundTheory_Arith_Abelian_trace_endTate_eq_degBilin
import Theorems.hex_23.hex_52.Thm_GroundTheory_Arith_Abelian_tateModule_basis


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open Polynomial WeierstrassCurve PadicInt
universe u
variable {F : Type u} [Field F] [IsAlgClosed F] [DecidableEq F]
open TateCharpoly
variable {E : WeierstrassCurve F} [E.IsElliptic] (ℓ : ℕ) [hℓ : Fact ℓ.Prime]
variable {ℓ}
namespace GroundTheory.Arith.Abelian
theorem _root_.solution [hℓF : Fact ((ℓ : F) ≠ 0)] (a : isogEnd E) :
    (endTate ℓ a).charpoly =
      X ^ 2 - C ((degBilin a 1 : ℤ) : ℤ_[ℓ]) * X + C ((homDeg a : ℤ) : ℤ_[ℓ]) := by
  classical
  obtain ⟨b⟩ := tateModule_basis E ℓ hℓF.out
  rw [← LinearMap.charpoly_toMatrix (endTate ℓ a) b, Matrix.charpoly_fin_two,
    ← LinearMap.trace_eq_matrix_trace, LinearMap.det_toMatrix, trace_endTate_eq_degBilin hℓF.out,
    det_endTate hℓF.out]
end GroundTheory.Arith.Abelian
