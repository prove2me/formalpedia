-- Prove2me | solution 1 for Formalism.L2.Pj.CompSplitPfB.cspB_idem_field_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:37:17.635894+00:00
-- url     : https://prove2.me/submissions/cb50f0db-9137-4c6f-97af-7171960a5470

import Definitions.hex_2f.hex_fe.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsGenFrGenFr
import Definitions.hex_09.hex_c4.Def_Formalism_LocalToGlobal_ProjectiveLattices_PetersonNormSubspace
import Definitions.hex_84.hex_5f.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompFin
import Definitions.hex_ec.hex_1c.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompSplitPfA
import Definitions.hex_31.hex_45.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompSplitPfB
import Theorems.hex_b0.hex_31.Thm_Formalism_L2_Pj_CompSplitPfB_cspB_idem_spec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj Formalism.L2.Pj.CompSplitPfB
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
variable (C : Set (Xo.XF c)) (hC : IsClopen C)
namespace Formalism.L2.Pj.CompSplitPfB
theorem _root_.solution {K' : Type} [Field K'] [Algebra c.F K'] (x : Sp K' ⟶ Xo.X)
    (hx : x ≫ Xo.s = sOf c K') (q : PrimeSpectrum K') (hq : cspB_lift x hx q ∉ C) :
    cspB_idem C hC x hx = 0 := by
  have h1 : cspB_idem C hC x hx ∈ q.asIdeal := by
    by_contra h
    exact hq ((cspB_idem_spec C hC x hx q).mp h)
  by_contra hne
  exact q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 (Ne.isUnit hne))
end Formalism.L2.Pj.CompSplitPfB
