-- Prove2me | solution 3 for GlobalTheory.TriangleSign.sumHom_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:07:52.018873+00:00
-- url     : https://prove2.me/submissions/5bec7244-2a0b-4f65-bf49-f6cc0750c482

import Mathlib
import Definitions.hex_0f.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HESmulRight
import Definitions.hex_46.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinsumNormNeg
import Definitions.hex_ff.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaTripleConstantEqCocycleSum
import Definitions.hex_eb.hex_08.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaTripleConstantEqNegOnePow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.InertSign
open scoped BigOperators
open GlobalTheory GlobalTheory.TriangleSign
theorem solution {V R ι : Type} [Fintype ι] [AddCommGroup V] [CommRing R] (X : ι → R →+ V) (a : ι → R) :
    sumHom X a = ∑ i, X i (a i) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold sumHom; first | rfl | simp_all | ring | omega | grind | aesop)
