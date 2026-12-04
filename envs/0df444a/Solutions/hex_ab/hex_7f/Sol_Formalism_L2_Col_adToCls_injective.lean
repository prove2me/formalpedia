-- Prove2me | solution 1 for Formalism.L2.Col.adToCls_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T10:00:01.981026+00:00
-- url     : https://prove2.me/submissions/41d2b925-9bcb-4af3-bd9b-82bdc1d5a235

import Definitions.hex_86.hex_c4.Def_Formalism_LocalToGlobal_Columns_RecLevel
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Definitions.hex_63.hex_5a.Def_Formalism_LocalToGlobal_Columns_RecLevelCls
import Theorems.hex_62.hex_d3.Thm_Formalism_L2_Col_adToCls_mk
import Theorems.hex_2c.hex_b6.Thm_Formalism_L2_Col_rlc_rel_of_orbit
import Theorems.hex_de.hex_86.Thm_Formalism_L2_Col_rlc_mk_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.DIV (Pl kP St redAt redFn)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n] (ST SG : Finset (Pl E)) (H : Subgroup (GLG E n SG))
namespace Formalism.L2.Col
theorem _root_.solution : Function.Injective (adToCls hc n ST SG H) := by
  intro c c'
  induction c using Quotient.inductionOn' with
  | h x =>
  induction c' using Quotient.inductionOn' with
  | h y =>
    intro h
    rw [adToCls_mk, adToCls_mk] at h
    obtain ⟨a, ha⟩ := MulAction.orbitRel_apply.1 (Quotient.exact h)
    obtain ⟨γ, k, -, -, e⟩ := rlc_rel_of_orbit hc n ST SG H a ha.symm
    exact (rlc_mk_eq hc n ST SG H γ k e).symm
end Formalism.L2.Col
