-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBG.vLet_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T18:46:16.429535+00:00
-- url     : https://prove2.me/submissions/b7e0b48b-b92a-478f-9937-eb063da70ba1

import Definitions.hex_37.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BaseIndexConstantInjective
import Definitions.hex_30.hex_ea.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SigmaFiniteOfHaar
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_1e.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralIdentities
import Definitions.hex_6e.hex_b5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdjointInverseTranslate_LyQminorLeft
import Definitions.hex_48.hex_ef.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GroupFactorizationHolds
import Definitions.hex_93.hex_11.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_UnitaryWeylNormalHolds
import Definitions.hex_6d.hex_74.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SmoothLevOfLoc
import Theorems.hex_a8.hex_04.Thm_Formalism_FourierDecayAlt_P_PBG_one_mem_Sset
import Theorems.hex_f8.hex_88.Thm_AAInvW_left_aa
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_67.hex_56.Thm_Formalism_QuantumDeterminants_diagonal_inverse_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBG
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P.PBG
theorem _root_.solution {k r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (z z' : Fin (2 * r + k + 1) → ℂ)
    (hz : inWb k r z) (hz' : inWb k r z') (j : ℕ) (hj : j ≤ r) (l : C.Letter) (e : Fin 2) (K : B.Mat k r → E)
    (s g : B.Mat k r) (hs : s ∈ Sset k r z) (hg : g ∈ B.GV k r) :
    D.vLet k r z z' j hj l e K (s * g) = D.vLet k r z z' j hj l e (fun x => K (s * x)) g := by
  have hD : Dmin k r z z' (s * g) ⟨j, by omega⟩ = Dmin k r z z' g ⟨j, by omega⟩ := by
    have := Formalism.QuantumDeterminants.diagonal_inverse_holds k r z z' hz hz' s hs 1 (one_mem_Sset k r z') g ⟨j, by omega⟩
    rwa [Matrix.mul_one] at this
  have hA := AAInvW.left_aa E k r z (j - e) (by omega) ((l.2 : ℂ) + ((2 * r + k : ℕ) : ℂ) / 2)
    ((l.2 : ℂ) - ((2 * r + k : ℕ) : ℂ) / 2) K s g hs hg
  unfold D.vLet
  rw [hD, hA.1.symm, hA.2.symm]
end Formalism.FourierDecayAlt.P.PBG
