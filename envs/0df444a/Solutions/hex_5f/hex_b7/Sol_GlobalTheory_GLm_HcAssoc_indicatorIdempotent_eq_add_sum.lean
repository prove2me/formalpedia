-- Prove2me | solution 1 for GlobalTheory.GLm.HcAssoc.indicatorIdempotent_eq_add_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T09:01:46.786514+00:00
-- url     : https://prove2.me/submissions/b5730d51-482d-4db9-bc71-d3b9fade5826

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_b4.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlockParabolicUnitriangularSubgroupsGLnPrimeFielStatement
import Definitions.hex_7f.hex_76.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlockParabolicProductExtendedByZeroAssoc
import Theorems.hex_63.hex_33.Thm_GlobalTheory_T_blockParabolic_unitriangular_subgroups_GLnPrimeField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GLm GlobalTheory.GLm.HcAssoc
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
variable {g : ℕ} [Fact g.Prime]
namespace GlobalTheory.GLm.HcAssoc
theorem _root_.solution {a b n : ℕ} (hn : n = a + b) :
    cP g a n = ((Fintype.card (Gn g a) : ℂ) * (Fintype.card (Gn g b) : ℂ) * (g : ℂ) ^ (a * b))⁻¹ := by
  subst hn
  unfold cP
  rw [(GlobalTheory.T.blockParabolic_unitriangular_subgroups_GLnPrimeField g a b (a + b) rfl).2.2.2.2.2, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow]
end GlobalTheory.GLm.HcAssoc
