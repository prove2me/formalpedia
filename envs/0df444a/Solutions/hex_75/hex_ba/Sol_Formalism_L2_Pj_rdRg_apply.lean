-- Prove2me | solution 1 for Formalism.L2.Pj.rdRg_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:27:56.592138+00:00
-- url     : https://prove2.me/submissions/ab99e832-1217-4a83-9f19-c5022cf74148

import Definitions.hex_a9.hex_df.Def_Formalism_LocalToGlobal_ProjectiveLattices_TieReadingOf
import Definitions.hex_4d.hex_15.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspMulOf
import Definitions.hex_6b.hex_af.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfS
import Definitions.hex_90.hex_9f.Def_Formalism_LocalToGlobal_ProjectiveLattices_ZeroWeightAlgebraicPart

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
variable (h : LawsP T) {j : ℕ} (hj : InR D j) (hG : GenFrEx (T.Q.Xo j) T.Q.c)
  {κ : Comp (T.Q.Xo j) T.Q.c → (T.U j T.σ₀).Comp} (hκ : KappaTie j hG κ) (Z : Comp (T.Q.Xo j) T.Q.c)
  {x₀ : Frame ((T.U j T.σ₀).X (κ Z)).Ψ D.R.r} (hx0 : x₀ ∈ ((T.U j T.σ₀).X (κ Z)).dom)
namespace Formalism.L2.Pj
theorem _root_.solution (b : BcR h j) (hb : PsiC h hj hG Z b ∈ RgR h hj hG Z) :
    rdRg h hj hG hκ Z hx0 ⟨PsiC h hj hG Z b, hb⟩ = thR h hj hx0 b.1 :=
  thR_congr h hj hG hκ Z hx0 _ b (preR_spec h hj hG Z _)
end Formalism.L2.Pj
