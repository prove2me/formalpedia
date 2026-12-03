-- Prove2me | solution 1 for Formalism.L2.DIV.sd_nabStd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T08:12:09.900555+00:00
-- url     : https://prove2.me/submissions/cbce9290-ef6e-409e-b758-2225e34a4669

import Definitions.hex_8c.hex_86.Def_Formalism_LocalToGlobal_Columns_CoefModB
import Definitions.hex_01.hex_1b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_NablaIndependenceHolds
import Definitions.hex_c4.hex_0d.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_NablaRoundFreeHolds
import Definitions.hex_0a.hex_ee.Def_Formalism_GradedWeylDivisibility_StatementE
import Definitions.hex_1a.hex_a0.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_StdDual
import Theorems.hex_c4.hex_d8.Thm_Formalism_L2_DIV_sd_span_bidK
import Theorems.hex_43.hex_7a.Thm_Formalism_L2_DIV_sd_gen_range
import Theorems.hex_7c.hex_4f.Thm_Formalism_L2_DIV_nb_map_nablaSq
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
theorem _root_.solution (lam : ι → DomWeight n) : nabStd K lam = Submodule.span (𝓞 K) (Set.range (sdV K lam)) := by
  have h : (fun τ => (nablaSq (𝓞 K) n (lam τ)).map (toK K _)) =
      fun τ => Submodule.span (𝓞 K) (Set.range (sdBetaK K (lam τ).natW)) :=
    funext fun τ => (nb_map_nablaSq (𝓞 K) (lam τ)).trans (sd_span_bidK K _)
  rw [nabStd, h, nb_tensorLat_span, sd_gen_range]
  rfl
end Formalism.L2.DIV
