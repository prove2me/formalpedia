-- Prove2me | solution 1 for P2M_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_GQ_decomp__8b95d52c3023
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T10:03:01.463478+00:00
-- url     : https://prove2.me/submissions/d114a8a1-94f3-4e91-95fa-b0f72148415d

import Definitions.hex_97.hex_a9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAGQQSSFCut
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Definitions.hex_90.hex_52.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCRadSpSmooth
import Definitions.hex_62.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAGQQSSFSS
import Theorems.hex_f1.hex_76.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_GQ_sum_pj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SSn Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.GQ
noncomputable section
variable {P : M.Par} {A : Type} [Ring A] [Algebra ℂ A]
variable (κ : (M.Ty P → ℂ) →ₐ[ℂ] A) (S : ℕ → A)
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.GQ
theorem _root_.solution (a : A) : a = ∑ ρ', ∑ ρ, pj κ ρ' * a * pj κ ρ := by
  calc a = 1 * a * 1 := by rw [one_mul, mul_one]
    _ = (∑ ρ', pj κ ρ') * a * (∑ ρ, pj κ ρ) := by rw [sum_pj κ]
    _ = ∑ ρ', ∑ ρ, pj κ ρ' * a * pj κ ρ := by
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ρ' _ => ?_
      rw [Finset.mul_sum]
end Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.GQ
