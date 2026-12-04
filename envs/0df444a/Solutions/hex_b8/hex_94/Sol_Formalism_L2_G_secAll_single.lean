-- Prove2me | solution 1 for Formalism.L2.G.secAll_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T09:46:58.029271+00:00
-- url     : https://prove2.me/submissions/f18febbb-fd31-4a2f-9721-786d67b3c6e4

import Definitions.hex_d2.hex_0e.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_ComplSmulMapE
import Definitions.hex_08.hex_dd.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_ComplSmulMapENe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Matrix Formalism.UG Formalism.MainNotions.G
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.G
variable (F : Type) [Field F] [NumberField F] (E : Type) [Field E] [Algebra F E]
  {n : Type} [Fintype n] [DecidableEq n] (σE : E →ₐ[F] E) (J : Matrix n n E)
variable {κ : Type} [Fintype κ] [DecidableEq κ] (S : κ → HeightOneSpectrum (𝓞 F)) (hS : Function.Injective S)
namespace Formalism.L2.G
theorem _root_.solution (v : κ) (X : UPts σE J ((S v).adicCompletion F)) :
    secAll F E σE J S hS (Pi.mulSingle v X) = secU F E σE J (S v) X :=
  MonoidHom.noncommPiCoprod_mulSingle _ _ _
end Formalism.L2.G
