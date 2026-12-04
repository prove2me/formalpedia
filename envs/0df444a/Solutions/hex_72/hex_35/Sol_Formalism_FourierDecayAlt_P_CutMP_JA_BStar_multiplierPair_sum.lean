-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.BStar.multiplierPair_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T00:05:49.065677+00:00
-- url     : https://prove2.me/submissions/a1225780-a801-4381-90a3-fa52ebfd66f8

import Definitions.hex_63.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJA
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Definitions.hex_a4.hex_eb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABStar
import Theorems.hex_e3.hex_46.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_BStar_multiplierPair_add
import Theorems.hex_c8.hex_4a.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_BStar_multiplierPair_zero
import Theorems.hex_53.hex_38.Thm_Formalism_FourierDecayAlt_P_MAx1_multiplierPair_add
import Theorems.hex_32.hex_bc.Thm_Formalism_FourierDecayAlt_P_MAx1_multiplierPair_zero
import Theorems.hex_05.hex_c2.Thm_Formalism_FourierDecayAlt_P_Mx2_multiplierPair_add
import Theorems.hex_d1.hex_ad.Thm_Formalism_FourierDecayAlt_P_Mx2_multiplierPair_zero
import Theorems.hex_13.hex_e7.Thm_Formalism_FourierDecayAlt_P_Mx4_multiplierPair_add
import Theorems.hex_0c.hex_c0.Thm_Formalism_FourierDecayAlt_P_Mx4_multiplierPair_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.BStar
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.P.MAx2.Adj Formalism.FourierDecayAlt.P.MAx1.An MeasureTheory
open scoped ComplexConjugate
noncomputable section
variable (P : M.Par)
namespace Formalism.FourierDecayAlt.P.CutMP.JA.BStar
theorem _root_.solution {ι : Type} (s : Finset ι) (f fb : ι → (DQ P).R) :
    ∑ i ∈ s, (DQ P).fnP (f i) (fb i) = (DQ P).fnP (∑ i ∈ s, f i) (∑ i ∈ s, fb i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, Finset.sum_empty, multiplierPair_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha, ih, multiplierPair_add]
end Formalism.FourierDecayAlt.P.CutMP.JA.BStar
