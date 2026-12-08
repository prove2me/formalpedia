-- Prove2me | solution 3 for GlobalTheory.ThetaGLSub.SumProper.rhoQ_mk
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:00:20.838487+00:00
-- url     : https://prove2.me/submissions/10c9b605-93c9-4180-a111-fa3903dfc88b

import Mathlib
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_95.hex_45.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HypothesesAbsDet_6833bb21ab80e2a5
import Definitions.hex_ad.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSubAug
import Definitions.hex_81.hex_32.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaSubmoduleChainBoundedStatement
import Definitions.hex_cb.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EventuallyCompSideMulEq
import Definitions.hex_cc.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaSubmoduleSupNeTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThetaGL GlobalTheory.ThetaGLSub
open scoped TensorProduct
open GlobalTheory GlobalTheory.ThetaGLSub GlobalTheory.ThetaGLSub.SumProper
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n m : ℕ}
theorem solution (M : Submodule ℂ (Matrix (Fin n) (Fin m) k → ℂ))
    (hM : ∀ g : GL (Fin m) k, ∀ Φ ∈ M, om 1 g (1 : GL (Fin n) k) Φ ∈ M) (g : GL (Fin m) k)
    (Φ : SB (Matrix (Fin n) (Fin m) k)) :
    rhoQ M hM g ((res M).mkQ Φ) = (res M).mkQ (rhoS k n m g Φ) := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold rhoQ; try unfold res; try unfold mkQ; first | rfl | omega | ring | norm_num | simp_all | grind)
