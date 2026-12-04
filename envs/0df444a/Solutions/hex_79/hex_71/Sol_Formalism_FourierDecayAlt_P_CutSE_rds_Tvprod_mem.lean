-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutSE.rds_Tvprod_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T13:17:23.650732+00:00
-- url     : https://prove2.me/submissions/a618ccf6-9838-4d4e-aa4c-b092eb3676df

import Definitions.hex_32.hex_67.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadialIdentityOfQuadratic
import Definitions.hex_ab.hex_d5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDIdentSpec
import Theorems.hex_5b.hex_89.Thm_Formalism_FourierDecayAlt_P_CutSE_rds_mat_prod_mem
import Theorems.hex_e0.hex_5f.Thm_Formalism_FourierDecayAlt_P_CutSE_matrix_fin_two_entries_mem
import Theorems.hex_a7.hex_a4.Thm_Formalism_FourierDecayAlt_P_Qx7_Rep_cbi
import Theorems.hex_7d.hex_23.Thm_Formalism_FourierDecayAlt_P_Qx7_Rep_pb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5
variable {A : Type} [Ring A] [Algebra ℂ A] (S : Subalgebra ℂ A)
variable {r : ℕ} (L : R.LevelData A r)
namespace Formalism.FourierDecayAlt.P.CutSE
theorem _root_.solution (hp : ∀ l, L.pb l ∈ S) (hc : ∀ l, L.cb l ∈ S) (hci : ∀ l, L.cbi l ∈ S) (Y : ℂ) :
    ∀ i j, L.Tvprod Y i j ∈ S := by
  refine rds_mat_prod_mem S _ fun M hM => ?_
  obtain ⟨l, rfl⟩ := List.mem_ofFn.1 (List.mem_reverse.1 hM)
  exact matrix_fin_two_entries_mem S (S.sub_mem (S.algebraMap_mem Y) (hp l)) (S.neg_mem (hc l)) (hci l) S.zero_mem
end Formalism.FourierDecayAlt.P.CutSE
