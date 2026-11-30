-- Prove2me | solution 1 for GlobalTheory.Dict.Stab.lin_eq_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T00:36:30.811965+00:00
-- url     : https://prove2.me/submissions/7f7a8534-3c61-4868-b503-ad536474b914

import Mathlib
import Definitions.hex_9a.hex_38.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsStabForm
import Definitions.hex_a5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties
import Definitions.hex_8b.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsIntegralDetSubOne
import Definitions.hex_e9.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DetFrameNeZero
import Theorems.hex_c2.hex_5d.Thm_GlobalTheory_Dict_Stab_quo_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.Stab
open Matrix NumberField GlobalTheory GlobalTheory.SW GlobalTheory.SW.Lev GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} {X : Data E r}
variable {D : SW.Level X} {𝔐 : Ideal (𝓞 E)}
namespace GlobalTheory.Dict.Stab
theorem _root_.solution {M : ℕ} (hM : M ≠ 0) (ga : GL (Fin r) E) (u : Fin r → E) :
    lin ga u = u + M • quo ga M u := by
  have : (M : E) ≠ 0 := Nat.cast_ne_zero.2 hM
  rw [quo_apply, ← Nat.cast_smul_eq_nsmul E, smul_smul, mul_inv_cancel₀ this, one_smul, add_sub_cancel]
end GlobalTheory.Dict.Stab
