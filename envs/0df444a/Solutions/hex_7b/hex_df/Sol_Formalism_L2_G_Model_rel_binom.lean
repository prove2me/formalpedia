-- Prove2me | solution 1 for Formalism.L2.G.Model.rel_binom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:00:06.747927+00:00
-- url     : https://prove2.me/submissions/a6c3a810-7c06-48dc-b2a0-1faa76d22361

import Definitions.hex_ed.hex_02.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_SwRowGenMonomial
import Definitions.hex_e4.hex_c8.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_ElementaryDivisorBasis
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_51.hex_0f.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_SpanTopOf
import Theorems.hex_1a.hex_f6.Thm_Formalism_L2_G_Model_rel_EV
import Theorems.hex_c3.hex_8e.Thm_Formalism_L2_G_Model_rel_one
import Theorems.hex_98.hex_e3.Thm_Formalism_L2_G_Model_rel_sub
import Theorems.hex_c3.hex_b1.Thm_Formalism_L2_G_Model_rel_smul
import Theorems.hex_7e.hex_fa.Thm_Formalism_L2_G_Model_rel_list
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_09.hex_7c.Thm_Formalism_L2_G_Model_sw_pow_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility
variable (K : Type) [Field K] (k : ℕ) (ν : Fin k → ℕ)
variable {K k ν}
namespace Formalism.L2.G.Model
theorem _root_.solution [CharZero K] (a : Fin k) (j : ℕ) :
    Rel (binomE (EV K k ν) a j) (rowDivL K a a j) := by
  intro x
  have h1 : Rel (binomE (EV K k ν) a j) (((j.factorial : K)⁻¹) •
      ((List.range j).map fun i : ℕ => DL K (n := k) a a - (i : K) • (1 : Module.End K (PK K k))).prod) :=
    rel_smul _ (rel_list _ _ _ fun i => rel_sub (rel_EV a a) (rel_smul _ rel_one))
  rw [h1 x, LinearMap.smul_apply, ← sw_pow_eq K a, smul_smul,
    inv_mul_cancel₀ (by exact_mod_cast j.factorial_ne_zero), one_smul]
  rfl
end Formalism.L2.G.Model
