-- Prove2me | solution 1 for Formalism.L2.Col.colStep_U
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T05:58:03.816503+00:00
-- url     : https://prove2.me/submissions/4954c492-6c43-498a-b4eb-4dae3be14f80

import Definitions.hex_3c.hex_63.Def_Formalism_LocalToGlobal_Columns_RecLevelAsm
import Definitions.hex_eb.hex_f0.Def_Formalism_LocalToGlobal_Columns_RecLevelLocP
import Definitions.hex_1b.hex_67.Def_Formalism_LocalToGlobal_HermitianForms_IsLocBasis
import Definitions.hex_11.hex_47.Def_Formalism_LocalToGlobal_Columns_RecLevelStep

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
open Formalism.L2.DIV (Pl kP)
open Formalism.BasicNotions (Ranks)
variable {X : Fields} {Pr : Primes X} {R : Ranks}
namespace Formalism.L2.Col
theorem _root_.solution (hc : Formalism.BasicNotions.CMData X.F X.E) (hX : X.Ok) (hPr : Pr.Ok) (Ch : Chars X Pr R.m) (σ₀ : X.K →+* ℂ) (u : Pr.Word) (j : ℕ) :
    (colStep hc hX hPr Ch σ₀ u j).U = colU hc Ch u j := rfl
end Formalism.L2.Col
