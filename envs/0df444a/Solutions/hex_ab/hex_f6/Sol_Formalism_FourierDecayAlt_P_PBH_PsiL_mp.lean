-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBH.PsiL_mp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T20:43:31.382343+00:00
-- url     : https://prove2.me/submissions/2380f1f6-894e-4de7-b4aa-3e600a3394e2

import Definitions.hex_fd.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LinearFormRadicalRankOne
import Definitions.hex_54.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OuterProductMatrix
import Theorems.hex_b4.hex_0c.Thm_Formalism_FourierDecayAlt_P_PBH_srcQ_mp
import Theorems.hex_8d.hex_34.Thm_Formalism_FourierDecayAlt_P_PBH_coreQ_mp
import Theorems.hex_08.hex_f2.Thm_Formalism_FourierDecayAlt_P_PBH_tgtQ_mp
import Theorems.hex_4f.hex_09.Thm_Formalism_FourierDecayAlt_P_PBH_PsiL_eq
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ComplexConjugate
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.style.haveILetI false
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBH
open Dx2.Split Dx2.SplitM
variable {k j ρ : ℕ}
namespace Formalism.FourierDecayAlt.P.PBH
theorem _root_.solution : MeasurePreserving (fun z : U.RC k j (1 + ρ) × U.RC k 1 ρ => (XC z.1 z.2, aC z.1)) volume volume := by
  have e : (fun z : U.RC k j (1 + ρ) × U.RC k 1 ρ => (XC z.1 z.2, aC z.1)) = tgtQ ∘ coreQ ∘ srcQ :=
    funext PsiL_eq
  rw [e]
  exact tgtQ_mp.comp (coreQ_mp.comp srcQ_mp)
end Formalism.FourierDecayAlt.P.PBH
