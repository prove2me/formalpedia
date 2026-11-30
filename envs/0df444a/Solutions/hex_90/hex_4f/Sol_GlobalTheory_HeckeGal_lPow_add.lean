-- Prove2me | solution 1 for GlobalTheory.HeckeGal.lPow_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-24T18:07:08.430805+00:00
-- url     : https://prove2.me/submissions/a76b9322-7cb9-4165-bf4f-1c0b9be6df75

import Mathlib
import Definitions.hex_8f.hex_e2.Def_Formalism_LocalToGlobal_UnitaryNorms_IsUnitaryNormOf
import Definitions.hex_38.hex_d9.Def_ReciprocityTheory_GaloisValuations_Global
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Theorems.hex_ed.hex_03.Thm_GlobalTheory_HeckeGal_finite_support_lPow
import Theorems.hex_73.hex_07.Thm_GlobalTheory_HeckeGal_locPow_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host
open GlobalTheory GlobalTheory.HeckeGal
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.HeckeGal
theorem _root_.solution (ι : Qbar l ≃+* ℂ) (n n' : (E →+* ℂ) → ℤ) (x : Ideles E) :
    lPow ι (n + n') x = lPow ι n x * lPow ι n' x := by
  unfold lPow
  rw [← finprod_mul_distrib (finite_support_lPow ι n x) (finite_support_lPow ι n' x)]
  exact finprod_congr fun v => locPow_add ι n n' v
    (left_ne_zero_of_mul_eq_one (congrArg (fun y : AdeleRing (𝓞 E) E => y.2 v) x.mul_inv))
end GlobalTheory.HeckeGal
