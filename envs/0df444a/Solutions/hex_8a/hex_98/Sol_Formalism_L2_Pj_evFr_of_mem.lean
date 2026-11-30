-- Prove2me | solution 1 for Formalism.L2.Pj.evFr_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:38:19.58966+00:00
-- url     : https://prove2.me/submissions/16df20d2-c807-4dac-bc9d-65a519309e70

import Definitions.hex_a9.hex_df.Def_Formalism_LocalToGlobal_ProjectiveLattices_TieReadingOf
import Definitions.hex_4d.hex_15.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspMulOf
import Definitions.hex_6b.hex_af.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfS
import Definitions.hex_90.hex_9f.Def_Formalism_LocalToGlobal_ProjectiveLattices_ZeroWeightAlgebraicPart
import Theorems.hex_af.hex_5a.Thm_Formalism_L2_Pj_frAt_of_mem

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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
variable {D : D7} {T : Top D}
namespace Formalism.L2.Pj
theorem _root_.solution (h : LawsP T) {j : ℕ} (hj : InR D j) {k : (T.U j T.σ₀).Comp}
    {x₀ : Frame ((T.U j T.σ₀).X k).Ψ D.R.r} (hx0 : x₀ ∈ ((T.U j T.σ₀).X k).dom) (f : T.R j)
    {x : Frame ((T.U j T.σ₀).X k).Ψ D.R.r} (hx : x ∈ ((T.U j T.σ₀).X k).dom) :
    evFr h hj hx0 f x = rdU (T.U j T.σ₀) f k x := by
  show rdU (T.U j T.σ₀) f k (frAt x₀ x) = _
  rw [frAt_of_mem x₀ hx]
end Formalism.L2.Pj
