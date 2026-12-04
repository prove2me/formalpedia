-- Prove2me | solution 1 for Formalism.L2.Col.tauOfC_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T11:15:31.489042+00:00
-- url     : https://prove2.me/submissions/7821c53a-058a-4e43-bcff-8a107c75f8df

import Mathlib
import Definitions.hex_71.hex_23.Def_Formalism_LocalToGlobal_Columns_AtTLemmas
import Definitions.hex_2f.hex_9e.Def_Formalism_LocalToGlobal_Columns_AtTOwedS
import Theorems.hex_f9.hex_9b.Thm_Formalism_L2_Col_existsUnique_sees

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
variable {X : Fields} {Pr : Primes X}
variable [Nonempty X.Tau]
namespace Formalism.L2.Col
theorem _root_.solution (hX : X.Ok) (hPr : Pr.Ok) (u : Pr.Word) (w : HeightOneSpectrum (𝓞 X.K))
    (hw : (Pr.T u : 𝓞 X.K) ∈ w.asIdeal) (P : {P // P ∈ Pr.vT u}) :
    SeesP w (tauOfC w P.1) P.1 ∨ SeesPbar w (tauOfC w P.1) P.1 :=
  Classical.epsilon_spec (p := fun τ => SeesP w τ P.1 ∨ SeesPbar w τ P.1) (existsUnique_sees hX hPr u w hw P).exists
end Formalism.L2.Col
