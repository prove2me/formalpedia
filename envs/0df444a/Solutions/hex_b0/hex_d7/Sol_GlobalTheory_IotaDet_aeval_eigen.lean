-- Prove2me | solution 1 for GlobalTheory.IotaDet.aeval_eigen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T10:47:11.392135+00:00
-- url     : https://prove2.me/submissions/4c9f6632-ef2e-41e7-abff-e86122dbf628

import Mathlib
import Definitions.hex_84.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SandwichMaps
import Definitions.hex_c3.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FontaineAinfLocalDomainXiAdicOrderStatement
import Definitions.hex_14.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulMemRange
import Definitions.hex_9c.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharmatrixBlockDiagonal
import Definitions.hex_57.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TiltLatticeBoundSecond

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open WittVector Ideal Matrix GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps
open GlobalTheory GlobalTheory.IotaDet
namespace GlobalTheory.IotaDet
theorem _root_.solution {R C : Type} [CommRing R] [Field C] [Algebra R C] {h : ℕ}
    (M : Matrix (Fin h) (Fin h) C) (c : C) (u : Fin h → C) (hu : Matrix.toLin' M u = c • u)
    (Q : Polynomial R) : Matrix.toLin' (Polynomial.aeval M Q) u = Polynomial.aeval c Q • u := by
  have hp : ∀ n : ℕ, Matrix.toLin' (M ^ n) u = c ^ n • u := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, Matrix.toLin'_mul_apply, hu, map_smul, ih, smul_smul, pow_succ']
  induction Q using Polynomial.induction_on' with
  | add q r hq hr => rw [map_add, map_add, LinearMap.add_apply, hq, hr, map_add, add_smul]
  | monomial n r =>
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, ← Algebra.smul_def,
      ← algebraMap_smul C r (M ^ n), map_smul, LinearMap.smul_apply, hp, smul_smul]
end GlobalTheory.IotaDet
