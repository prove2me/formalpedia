-- Prove2me | solution 1 for Formalism.L2.Col.PtY.mv_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T06:39:19.042718+00:00
-- url     : https://prove2.me/submissions/176c375d-4d2c-4d11-9784-9e3dafb4e5e7

import Definitions.hex_42.hex_e1.Def_Formalism_LocalToGlobal_Columns_DecoratedFrameDiagonalTwistDecoration
import Definitions.hex_01.hex_e9.Def_Formalism_LocalToGlobal_Columns_DilYStab
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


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
variable {X : Fields} {Pr : Primes X} {R : Ranks} {W : Wts X Pr.Word R}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ}
  {mu : Tup X.F X.E X.K S} {cst : LocCst X (rowSG Pr sel mu)} {L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K))} {u : Pr.Word} {m2 j : ℕ}
attribute [local instance] ptYAct
namespace Formalism.L2.Col
namespace PtY
theorem _root_.solution {b : L.β j} {x : PtY W cst L u m2 j b} {d' : DecoSet X.E (R.N j) (Pr.vT u) Pr.vGs}
    (h : DecoSet.SameOn (rowSG Pr sel mu) x.deco d') : x.mv d' = x.repl d' h := dif_pos h
end PtY
end Formalism.L2.Col
