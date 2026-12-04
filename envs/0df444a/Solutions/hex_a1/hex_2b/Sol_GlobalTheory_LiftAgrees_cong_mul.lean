-- Prove2me | solution 1 for GlobalTheory.LiftAgrees.cong_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:20:44.140101+00:00
-- url     : https://prove2.me/submissions/36df550a-a697-4157-90de-cf1dab494198

import Mathlib
import Definitions.hex_a7.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasWitness
import Definitions.hex_04.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelCharacterEmbeddingCompat
import Definitions.hex_d5.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CongruenceLatticeFractionalMultipleAgree
import Definitions.hex_0b.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsPrincipalLevelSubgroupOpen
import Definitions.hex_49.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PrincipalLevelEqHalfMarkingStabilizer
import Definitions.hex_32.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevAgreesOfIsLift

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.FrameEquiv
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level Host
open GlobalTheory.SW hiding Level
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj
open scoped TensorProduct ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LiftAgrees
open Formalism.IndefR Formalism.L2.DIV
namespace GlobalTheory.LiftAgrees
theorem _root_.solution {R : Type} [CommRing R] {n : ℕ} (K U : Matrix (Fin n) (Fin n) R) (M : ℕ) (x y w w' : Fin n → R)
    (e : y - K *ᵥ x = M • w) (e' : U *ᵥ x - x = M • w') : y - (K * U) *ᵥ x = M • (w - K *ᵥ w') := by
  rw [smul_sub, ← e, ← Matrix.mulVec_smul, ← e', ← Matrix.mulVec_mulVec, Matrix.mulVec_sub]
  abel
end GlobalTheory.LiftAgrees
