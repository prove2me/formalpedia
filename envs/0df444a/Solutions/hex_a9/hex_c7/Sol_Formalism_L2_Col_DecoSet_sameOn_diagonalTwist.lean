-- Prove2me | solution 1 for Formalism.L2.Col.DecoSet.sameOn_diagonalTwist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-08T01:35:53.255779+00:00
-- url     : https://prove2.me/submissions/562f9dd3-ce03-4e5a-901a-8ab77cd68a1f

import Definitions.hex_d4.hex_29.Def_Formalism_LocalToGlobal_Columns_RecChainYUnfPol
import Definitions.hex_42.hex_e1.Def_Formalism_LocalToGlobal_Columns_DecoratedFrameDiagonalTwistDecoration
import Theorems.hex_5e.hex_9d.Thm_Formalism_L2_Col_Deco_IsDnA_dia1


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
namespace DecoSet
theorem _root_.solution (B : Finset (HeightOneSpectrum (𝓞 E))) (P : ST) (a : (𝓞 E ⧸ P.1.asIdeal)ˣ) (d : DecoSet E n ST SG) :
    DecoSet.SameOn B d (d.dia1 P a) := fun _ _ => rfl
end DecoSet
end Formalism.L2.Col
