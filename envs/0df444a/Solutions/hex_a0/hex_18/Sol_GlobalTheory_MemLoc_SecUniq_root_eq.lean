-- Prove2me | solution 1 for GlobalTheory.MemLoc.SecUniq.root_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T06:59:25.581167+00:00
-- url     : https://prove2.me/submissions/6573fdce-5887-44f4-a1cb-27ada9242424

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_df.hex_72.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaBdRPlusSurjectiveKerUnitsEquivariantStatement
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_7d.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BdRPlusSimpleRootsSectionUniqueEquivariant

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.MemLoc GlobalTheory.MemLoc.SecUniq
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
namespace GlobalTheory.MemLoc.SecUniq
theorem _root_.solution {K R C : Type} [Field K] [CommRing R] [Field C] (θ : R →+* C)
    (hu : ∀ y : R, θ y ≠ 0 → IsUnit y) (o : K →+* R) (x : K) (y : R) (f : Polynomial K)
    (hy : θ y = θ (o x)) (h0 : f.eval x = 0) (h1 : f.derivative.eval x ≠ 0)
    (h2 : (f.map o).eval y = 0) : y = o x := by
  obtain ⟨k, hk⟩ := Polynomial.binomExpansion (f.map o) (o x) (y - o x)
  rw [add_sub_cancel, h2, Polynomial.derivative_map, Polynomial.eval_map_apply,
    Polynomial.eval_map_apply, h0, map_zero, zero_add] at hk
  have hθ : θ (y - o x) = 0 := by rw [map_sub, hy, sub_self]
  have hun : IsUnit (o (f.derivative.eval x) + k * (y - o x)) := by
    apply hu
    rw [map_add, map_mul, hθ, mul_zero, add_zero]
    exact (map_ne_zero (θ.comp o)).2 h1
  have : (o (f.derivative.eval x) + k * (y - o x)) * (y - o x) = 0 := by
    rw [hk]; ring
  exact sub_eq_zero.1 ((hun.mul_right_eq_zero).1 this)
end GlobalTheory.MemLoc.SecUniq
