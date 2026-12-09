-- Prove2me | solution 1 for Formalism.L2.Col.twApply_coordE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-09T00:01:28.633871+00:00
-- url     : https://prove2.me/submissions/bac2b57b-501c-4aaf-b600-bf75fc374758

import Definitions.hex_97.hex_e2.Def_Formalism_LocalToGlobal_Columns_ChainTwOk
import Definitions.hex_07.hex_42.Def_Formalism_LocalToGlobal_Columns_ChainTwPsi
import Theorems.hex_91.hex_07.Thm_Formalism_L2_Col_twApply_coord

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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {X : Fields} {Pr : Primes X} {R : Ranks}
namespace Formalism.L2.Col
theorem _root_.solution {E : Type} [Field E] {N : ℕ} (f : Sp E N ≃ₗ[E] Sp E N) (v : Sp E N) (l : Fin N) :
    f v l = ∑ s, v s * f (twE s) l :=
  twApply_coord f.toLinearMap v l
end Formalism.L2.Col
