-- Prove2me | solution 1 for Formalism.L2.Pj.nnKAt_depDataOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:08:44.374318+00:00
-- url     : https://prove2.me/submissions/f5956330-f074-45d5-b10a-c8693167a71d

import Definitions.hex_20.hex_9e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspidalL2Subspace
import Definitions.hex_94.hex_f6.Def_Formalism_LocalToGlobal_ProjectiveLattices_HalfOneAddSqrtNegIsIntegral
import Definitions.hex_7c.hex_83.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepthPins
import Definitions.hex_7a.hex_4a.Def_Formalism_LocalRingCardinality_DataErr
import Definitions.hex_b0.hex_4c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepthTie
import Theorems.hex_c0.hex_62.Thm_Formalism_L2_Pj_barE_barE
import Theorems.hex_77.hex_7b.Thm_Formalism_L2_Pj_piOf_eq_bar_iff
import Theorems.hex_de.hex_b6.Thm_Formalism_L2_Pj_bar_core
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions
variable {D : D7}
variable (T : Core D) (EX : ErrX D) (Tn : ℕ+) (vd : ℕ → ℝ) (aL aF : ℕ → (D.host.E →+* ℂ) × ℕ → ℕ) (nW Dp Dm : ℕ → ℕ)
namespace Formalism.L2.Pj
theorem _root_.solution [StarRing (𝓞 D.host.E)] {LL : Type} [Field LL] [NumberField LL] [Algebra (𝓞 D.host.E) LL]
    (h : LawsM T) (hE : HalfEX T EX) (j : ℕ) :
    nnKAt (H := T.Q.H) (LL := LL) (depDataOf T EX Tn vd aL aF nW Dp Dm) j =
      ∏ i : Fin 2, algebraMap (𝓞 D.host.E) LL (EX.piG i) ^ Dp j * algebraMap (𝓞 D.host.E) LL (barE D (EX.piG i)) ^ Dm j := by
  unfold nnKAt nnOf
  refine Finset.prod_congr rfl (fun i _ => ?_)
  beta_reduce
  have hp : (depDataOf T EX Tn vd aL aF nW Dp Dm).pi i = barE D (EX.piG i) := (piOf_eq_bar_iff T h EX i).2 (hE i)
  rw [hp, bar_core T, barE_barE]
  try rfl
end Formalism.L2.Pj
