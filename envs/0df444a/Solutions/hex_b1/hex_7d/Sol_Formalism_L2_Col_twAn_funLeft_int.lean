-- Prove2me | solution 1 for Formalism.L2.Col.twAn_funLeft_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-09T17:38:05.069176+00:00
-- url     : https://prove2.me/submissions/070baaee-0fea-4986-8917-88de6d447007

import Definitions.hex_20.hex_a7.Def_Formalism_LocalToGlobal_Columns_ChainTwCst
import Definitions.hex_03.hex_67.Def_Formalism_LocalToGlobal_Columns_ChainTwAn
import Theorems.hex_b1.hex_c9.Thm_Formalism_L2_Col_twAn_single_int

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
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {P : HeightOneSpectrum (𝓞 E)}
namespace Formalism.L2.Col
theorem _root_.solution {n' c' : ℕ} (s : Fin (n' + c')) (l : Fin n') :
    IntAt P (LinearMap.funLeft E E (Fin.castAdd c') (Pi.single s (1 : E)) l) := by
  rw [LinearMap.funLeft_apply]
  exact twAn_single_int s _
end Formalism.L2.Col
