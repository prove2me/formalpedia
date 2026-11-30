-- Prove2me | solution 1 for GlobalTheory.LocalInv.pow_finrank_eq_zero_of_isNilpotent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T02:32:52.342127+00:00
-- url     : https://prove2.me/submissions/119a638f-5e70-498c-8283-4582e44398b3

import Mathlib
import Definitions.hex_18.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RankOneUnitary
import Definitions.hex_54.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeightRegularOfExt
import Definitions.hex_62.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PowFinrankEqZeroOfIsNilpotent

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Module Polynomial
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain
open GlobalTheory.WeilDeligne
open GlobalTheory GlobalTheory.LocalInv
namespace GlobalTheory.LocalInv
theorem _root_.solution {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {N : End ℂ V} (hN : IsNilpotent N) : N ^ finrank ℂ V = 0 := by
  obtain ⟨m, hm⟩ := hN
  have h := Module.End.ker_pow_le_ker_pow_finrank N m
  rw [hm, LinearMap.ker_zero] at h
  exact LinearMap.ker_eq_top.mp (top_le_iff.mp h)
end GlobalTheory.LocalInv
