-- Prove2me | solution 1 for UpperTheory.V.SmallClassNumbers.act
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:19:34.703816+00:00
-- url     : https://prove2.me/submissions/b90d17a5-09dc-4433-add1-bd0da65b492b

import Definitions.hex_2c.hex_39.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SmallClassNumbers_ClassNumberThree
import Definitions.hex_5a.hex_30.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SmallClassNumbers_LenEqZeroIff
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply



set_option autoImplicit false
noncomputable section
open NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.Base UpperTheory.V.HV TensorProduct
open UpperTheory UpperTheory.V UpperTheory.V.SmallClassNumbers
variable (Ω : Type) [Field Ω] [CharZero Ω] (l : ℕ) [Fact l.Prime] (c : Coef l) (e : ℕ)
namespace UpperTheory.V.SmallClassNumbers
theorem _root_.solution (g : Ω ≃ₐ[ℚ] Ω) (m : QO l c.O) : twist₂ l (chiO ℚ Ω l c.O ^ (-(e : ℤ))) g m = chi Ω l c e g • m := by
  have h : (((chiO ℚ Ω l c.O ^ (-(e : ℤ))) g : c.Oˣ) : c.O) = chi Ω l c e g := by
    rw [MonoidHom.zpow_apply, chiO, MonoidHom.comp_apply, ← map_zpow]
    rfl
  rw [scalRep_apply, h]
end UpperTheory.V.SmallClassNumbers
