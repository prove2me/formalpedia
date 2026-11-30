-- Prove2me | solution 1 for GlobalTheory.ShapeNeg.card_ker_eq_card_quot_range
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:11:17.975545+00:00
-- url     : https://prove2.me/submissions/3eb0c7c4-ec09-4860-9c92-43c114953d5b

import Mathlib
import Definitions.hex_a9.hex_69.Def_Formalism_CharacterColumnKernels_StatementRho
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_54.hex_2b.Def_ReciprocityTheory_Hypotheses_GalCohDefs
import Definitions.hex_b0.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LevRepZApply
import Definitions.hex_48.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardH0LevelRepEq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.Gal
open GlobalTheory GlobalTheory.ShapeNeg
namespace GlobalTheory.ShapeNeg
theorem _root_.solution {O : Type} [CommRing O] {N : Type} [AddCommGroup N] [Module O N]
    [Finite N] (f : N →ₗ[O] N) :
    Nat.card (LinearMap.ker f) = Nat.card (N ⧸ LinearMap.range f) := by
  have h1 := Submodule.card_eq_card_quotient_mul_card (LinearMap.ker f)
  have h2 := Submodule.card_eq_card_quotient_mul_card (LinearMap.range f)
  have h3 : Nat.card (N ⧸ LinearMap.ker f) = Nat.card (LinearMap.range f) :=
    Nat.card_congr (f.quotKerEquivRange).toEquiv
  have hpos : 0 < Nat.card (LinearMap.range f) := Nat.card_pos
  rw [h3] at h1
  rw [h1] at h2
  nlinarith [h2]
end GlobalTheory.ShapeNeg
