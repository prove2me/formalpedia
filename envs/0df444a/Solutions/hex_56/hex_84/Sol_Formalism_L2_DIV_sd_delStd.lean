-- Prove2me | solution 1 for Formalism.L2.DIV.sd_delStd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T09:07:36.838706+00:00
-- url     : https://prove2.me/submissions/d823a062-717b-4cc6-9fbe-5699fc87824e

import Definitions.hex_8c.hex_86.Def_Formalism_LocalToGlobal_Columns_CoefModB
import Definitions.hex_01.hex_1b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_NablaIndependenceHolds
import Definitions.hex_c4.hex_0d.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_NablaRoundFreeHolds
import Definitions.hex_0a.hex_ee.Def_Formalism_GradedWeylDivisibility_StatementE
import Definitions.hex_1a.hex_a0.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_StdDual
import Theorems.hex_c1.hex_85.Thm_Formalism_L2_DIV_sd_span_wordK
import Theorems.hex_43.hex_7a.Thm_Formalism_L2_DIV_sd_gen_range
import Theorems.hex_9d.hex_73.Thm_Formalism_L2_DIV_natW_antitone
import Theorems.hex_4d.hex_75.Thm_Formalism_L2_DIV_nb_map_delSq
import Theorems.hex_18.hex_1b.Thm_Formalism_L2_DIV_nb_tensorLat_span


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions
variable (K : Type) [Field K] [NumberField K] {ι : Type} [Fintype ι] {n : ℕ}
namespace Formalism.L2.DIV
theorem _root_.solution (hE : Formalism.GradedWeylDivisibility.WeylEqDualNabla) (lam : ι → DomWeight n) :
    delStd K lam = Submodule.span (𝓞 K) (Set.range (sdU K lam)) := by
  have h : (fun τ => (delSq (𝓞 K) n (lam τ)).map (toK K _)) =
      fun τ => Submodule.span (𝓞 K) (Set.range (sdDeltaK K (lam τ).natW)) :=
    funext fun τ => (nb_map_delSq (𝓞 K) (lam τ)).trans (sd_span_wordK K hE _ (natW_antitone (lam τ)))
  rw [delStd, h, nb_tensorLat_span, sd_gen_range]
  rfl
end Formalism.L2.DIV
