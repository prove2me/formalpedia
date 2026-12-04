-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBFV.uInv_nice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T15:53:31.559757+00:00
-- url     : https://prove2.me/submissions/a8f2b82a-fc56-4e03-a90a-f787b69c1bd3

import Definitions.hex_eb.hex_41.Def_Formalism_HermitianCurvature_RealInputsClosedAdmissibleSettings
import Definitions.hex_66.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelFormSesquilinearFiniteClass
import Definitions.hex_1b.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositiveDensityModerateGrowth
import Definitions.hex_b3.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBFVnice
import Theorems.hex_e1.hex_73.Thm_Formalism_FourierDecayAlt_P_JCx2_mn_nice_add
import Theorems.hex_37.hex_3f.Thm_Formalism_FourierDecayAlt_P_JCx2_mn_nice_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Complex
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBFV
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Matrix
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
namespace Formalism.FourierDecayAlt.P.PBFV
theorem _root_.solution (Bs : RealPlaceData k r Wp Wq) (ε : ℝ) (s : ℂ) :
    ∀ (w : List C.Letter) (x : Wd.Ix (Fin w.length) → Mat k r → (Wq →L[ℂ] Wp)),
      (∀ e, JC.NiceCoef Bs ε (x e)) → ∀ e, JC.NiceCoef Bs ε (KB.uInv s w x e)
  | [], x, hx, e => hx e
  | l :: w, x, hx, e => by
    unfold KB.uInv
    split_ifs
    · exact solution Bs ε s w _ (fun e' => hx _) _
    · exact JCx2.mn_nice_add (solution Bs ε s w _ (fun e' => hx _) _)
        (JCx2.mn_nice_smul _ (solution Bs ε s w _ (fun e' => hx _) _))
    · exact JCx2.mn_nice_add (solution Bs ε s w _ (fun e' => hx _) _)
        (JCx2.mn_nice_smul _ (solution Bs ε s w _ (fun e' => hx _) _))
end Formalism.FourierDecayAlt.P.PBFV
