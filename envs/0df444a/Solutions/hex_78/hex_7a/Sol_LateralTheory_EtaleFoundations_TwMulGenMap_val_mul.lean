-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.TwMulGenMap.val_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:55:18.266795+00:00
-- url     : https://prove2.me/submissions/af94529f-2a5b-48c5-9d1f-149187801546

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_9d.hex_9b.Def_Development_EtaleCohomology_TateTwists_EtaleTateTwistTensorIsoOfGeneratorMapIso
import Definitions.hex_3f.hex_a1.Def_Development_EtaleCohomology_TateTwists_EtaleTateTwistMultiplicationGeneratorMapOfSectio

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
noncomputable section
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.TwMulGenMap
namespace LateralTheory.EtaleFoundations.TwMulGenMap
theorem _root_.solution {q : ℕ} [NeZero q] (a : (ZMod q)ˣ) (i j k : ℤ) (hk : i + j = k) :
    ((((a ^ i : (ZMod q)ˣ) : ZMod q).val * ((a ^ j : (ZMod q)ˣ) : ZMod q).val : ℕ) : ZMod q) =
      ((((a ^ k : (ZMod q)ˣ) : ZMod q).val : ℕ) : ZMod q) := by
  rw [Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ← Units.val_mul,
    ← zpow_add, hk]
end LateralTheory.EtaleFoundations.TwMulGenMap
