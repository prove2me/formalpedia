-- Prove2me | solution 1 for GlobalTheory.Glue.EvRing.repr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:47:03.446315+00:00
-- url     : https://prove2.me/submissions/6a32911d-bd00-4bba-80b0-56c1eee1343c

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_7b.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvOfFintype

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
noncomputable section
open GlobalTheory GlobalTheory.Glue GlobalTheory.Glue.EvRing
variable {p : ℕ} [hp : Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (O0 p) Ω]
namespace GlobalTheory.Glue.EvRing
theorem _root_.solution {d : ℕ} (e : Fin d → Ω) (a : Fin d → Lau p) (C : HahnSeries ℤ Ω)
    (h : ∀ r, C.coeff r = ∑ t, e t * zp Ω ((a t).coeff r)) :
    C = ∑ t, HahnSeries.C (e t) * (a t).map (zpH p Ω).toNonUnitalRingHom := by
  ext r
  rw [h r, HahnSeries.coeff_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, HahnSeries.map_coeff]
  rfl
end GlobalTheory.Glue.EvRing
