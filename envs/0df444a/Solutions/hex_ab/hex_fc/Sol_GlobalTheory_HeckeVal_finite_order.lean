-- Prove2me | solution 1 for GlobalTheory.HeckeVal.finite_order
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T01:50:31.610131+00:00
-- url     : https://prove2.me/submissions/795b9cfd-a808-4cfb-a5c6-812d10afdc2a

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_ed.hex_b1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsSpan
import Definitions.hex_6d.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryHeckeCharacterValues
import Theorems.hex_a9.hex_68.Thm_GlobalTheory_HeckeVal_exists_pow_sub_one
import Theorems.hex_5d.hex_7f.Thm_GlobalTheory_HeckeVal_finite_quot

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
open GlobalTheory GlobalTheory.HeckeVal
variable (D : D7)
variable {D} {N : ℕ} (χ : HeckeU D N)
namespace GlobalTheory.HeckeVal
theorem _root_.solution (u : (AE D)ˣ) (hu : IntU D u) : ∃ m : ℕ, 0 < m ∧ χ.f u ^ m = 1 := by
  obtain ⟨m, hm, hc⟩ := χ.cont
  obtain ⟨k, hk, hs⟩ := exists_pow_sub_one (OhE D) m (finite_quot D m hm) u hu.1 hu.2
  refine ⟨k, hk, ?_⟩
  rw [← map_pow]
  refine hc _ ⟨?_, ?_⟩ hs
  · rw [Units.val_pow_eq_pow_val]; exact pow_mem hu.1 _
  · rw [← inv_pow, Units.val_pow_eq_pow_val]; exact pow_mem hu.2 _
end GlobalTheory.HeckeVal
