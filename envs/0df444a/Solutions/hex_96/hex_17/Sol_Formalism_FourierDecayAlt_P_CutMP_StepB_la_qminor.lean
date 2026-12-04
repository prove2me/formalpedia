-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.StepB.la_qminor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T23:41:36.268502+00:00
-- url     : https://prove2.me/submissions/09813a88-a101-4bd1-81ed-df9352e753b5

import Definitions.hex_1f.hex_59.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRStepBRules
import Definitions.hex_e9.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadialRaisingTopOfParts
import Definitions.hex_dd.hex_c8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HasDerivAtNormPow
import Definitions.hex_c8.hex_aa.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRStepB
import Theorems.hex_2c.hex_21.Thm_Formalism_FourierDecayAlt_P_CutMP_StepB_posL_cI_comp
import Theorems.hex_c2.hex_b7.Thm_Formalism_FourierDecayAlt_P_GermSumLattices_cut_mem
import Theorems.hex_e8.hex_43.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_rep_qminor
import Theorems.hex_db.hex_b5.Thm_Formalism_FourierDecayAlt_P_PBN_MC_La_apply
import Theorems.hex_e7.hex_89.Thm_Formalism_FourierDecayAlt_P_PBN_MC_cI_inj
import Theorems.hex_da.hex_2d.Thm_Formalism_FourierDecayAlt_P_PBN_MC_map_qminor
import Theorems.hex_3a.hex_47.Thm_Formalism_FourierDecayAlt_P_PBN_MC_qminor_reindex
import Theorems.hex_4c.hex_61.Thm_Formalism_FourierDecayAlt_P_QuantumMinorExpansion_map_qminor
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_a4.hex_0b.Thm_Formalism_FourierDecayAlt_P_Qx2_good_qminor
import Theorems.hex_b3.hex_b7.Thm_Formalism_FourierDecayAlt_P_Qx5_rep_qminor
import Theorems.hex_9f.hex_89.Thm_Formalism_FourierDecayAlt_P_Ux11_loc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.StepB
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.Qx5 Formalism.FourierDecayAlt.P.Qx2 Formalism.FourierDecayAlt.P.PBN Formalism.FourierDecayAlt.P.PBN.MC
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open scoped ContDiff
variable {k r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {D : Set (Mx k r)} (hD : IsOpen D)
namespace Formalism.FourierDecayAlt.P.CutMP.StepB
theorem _root_.solution {f : Mx k r → E} (hf : SmoothLev k r 0 D f) {t : ℕ} (a b : Fin t → Fin (2 * r + k + 1)) (u : ℂ)
    {x : Mx k r} (hx : x ∈ Glev k r 0 ∩ D) :
    La hD ⟨cut k r 0 D f, cut_mem hD hf⟩ x (qminor (EA hD) a b u) = qminorOp (EH k r) a b u f x := by
  rw [La_apply]
  have e1 : ((qminor (EA (E := E) hD) a b u : SA E hD) : Module.End ℂ (VS k r 0 D E)) =
      qminor (Eh (E := E) (i := 0) hD) (cI ∘ a) (cI ∘ b) u := by
    have := map_qminor (SA E hD).val (EA hD) a b u
    rw [Subalgebra.coe_val] at this
    rw [this]
    exact qminor_reindex (Eh hD) cI cI_inj _ _ _
  rw [e1, rep_qminor hD _ _ _ _ _ hx]
  have hloc := (good_qminor (E := E) hD (cI ∘ a) (cI ∘ b) u).loc (cut k r 0 D f) f
    (fun x' hx' => cut_of_mem _ hx') _ hx
  rw [posL_cI_comp, posL_cI_comp] at hloc
  rw [posL_cI_comp, posL_cI_comp]
  exact hloc
end Formalism.FourierDecayAlt.P.CutMP.StepB
