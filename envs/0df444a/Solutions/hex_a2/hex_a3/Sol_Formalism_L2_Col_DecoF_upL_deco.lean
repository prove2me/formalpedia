-- Prove2me | solution 1 for Formalism.L2.Col.DecoF.upL_deco
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T02:45:38.912191+00:00
-- url     : https://prove2.me/submissions/f45fd65d-3563-4c3f-9efa-37147693f383

import Definitions.hex_d4.hex_29.Def_Formalism_LocalToGlobal_Columns_RecChainYUnfPol
import Definitions.hex_42.hex_e1.Def_Formalism_LocalToGlobal_Columns_DecoratedFrameDiagonalTwistDecoration
import Theorems.hex_c1.hex_5b.Thm_Formalism_L2_Col_DecoF_mv_deco
import Theorems.hex_1a.hex_c3.Thm_Formalism_L2_Col_DecoSet_sameOn_up

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Ker
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {ST SG Q : Finset (HeightOneSpectrum (𝓞 E))}
namespace Formalism.L2.Col
namespace DecoF
theorem _root_.solution (p : DecoF E n ST SG Q) (P : ST) (hne : conjPrime₂ P.1 ≠ P.1) (hQ : ∀ P' ∈ Q, P' ≠ P.1 ∧ P' ≠ conjPrime₂ P.1) (q : 𝓞 E)
    (x : p.deco.lv P) : (p.upL P q x).deco = p.deco.upL P q x := by
  exact DecoF.mv_deco (DecoSet.sameOn_up p.deco P hne hQ q (x := modP.rep x) (Quotient.out x).2)
end DecoF
end Formalism.L2.Col
