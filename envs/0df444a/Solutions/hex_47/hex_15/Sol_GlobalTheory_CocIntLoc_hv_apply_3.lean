-- Prove2me | solution 3 for GlobalTheory.CocIntLoc.hv_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:40:53.527732+00:00
-- url     : https://prove2.me/submissions/38542ead-2303-4370-9a61-e606df620039

import Mathlib
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
import Definitions.hex_c4.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HermitianCocycleIntegralOfLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Ker
open Formalism.L2.Col Formalism.HermitianLatticesTheory Formalism.L2.Th1.H
noncomputable section
open GlobalTheory GlobalTheory.CocIntLoc
variable {E : Type} [Field E] [NumberField E] [StarRing E] {ι : Type} [Fintype ι] {a b : ℕ}
theorem solution (sc : ℝ) (z w : VV ι a b) :
    HV sc z w = (sc : ℂ) * ∑ τ, ∑ i, ∑ j, z τ i j * (starRingEnd ℂ) (w τ i j) := by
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
  | (try unfold starRingEnd; first | rfl | simp_all | ring | omega | grind | aesop)
