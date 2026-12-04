-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NormalFormRelations.model_pt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T17:09:44.740882+00:00
-- url     : https://prove2.me/submissions/ac9cbdd0-ad62-4691-9174-eb0a511aa64f

import Definitions.hex_70.hex_fc.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_NFModel
import Definitions.hex_f4.hex_5c.Def_CompanionTheory_AutomorphicTheory_NumberFieldModels_ModelPt
import Definitions.hex_4c.hex_f9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MatrixUnitZeroZeroEqInsert
import Definitions.hex_d9.hex_b8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatBdd
import Definitions.hex_7f.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NFModelNFg
import Definitions.hex_da.hex_6c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelsOfBuiltSetting
import Definitions.hex_13.hex_37.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_NFFinal
import Theorems.hex_e6.hex_bb.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_model_nf
import Theorems.hex_d7.hex_3a.Thm_Formalism_FourierDecayAlt_P_AdicNeighbourhood_Near_prod
import Theorems.hex_89.hex_4b.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_prod
import Theorems.hex_29.hex_cc.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_prod
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_2f.hex_f3.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_nf_pointwise
import Theorems.hex_9a.hex_ff.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NormalFormRelations
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr
noncomputable section
namespace Formalism.FourierDecayAlt.P.NormalFormRelations
theorem _root_.solution {P : M.Par} {L : LevelData (MA.A P (MA.DQ P)) P.r} (hP : P.OK) (hM : MA.IsModelLevel P (MA.DQ P) L)
    {l0 : ℕ} (h1 : 1 ≤ l0) (h2 : l0 ≤ P.k) {w : List C.Letter} (hw : KB.CutWord P l0 w) (a : Ix (Fin w.length))
    (s : ℕ) :
    ∃ (m : ℕ) (b : Fin m → MA.A P (MA.DQ P)) (u : Fin m → List (MA.A P (MA.DQ P))),
      (∀ j, b j ∈ Submonoid.closure (MA.bddSet P L)) ∧
      (∀ j, (u j).length = w.length ∧ ∀ x ∈ u j, x ∈ MA.hatSet P L) ∧
      ∀ f g : M.Ty P → MA.SmQ P.r P.TT,
        (∀ ρ q, MA.evQ P (g ρ) q = ((MA.Gq P q ^ s : ℝ) : ℂ) * MA.evQ P (f ρ) q) → ∀ (q : MA.Qp P.r P.TT) ρ,
        MA.evQ P (MA.actA P (gM P l0 L (D.positionted w) a) g ρ) q =
          ((MA.Gq P q ^ s : ℝ) : ℂ) * ((∏ l, q.1.1 l) * q.1.2)⁻¹ ^ w.length *
            ∑ j, MA.evQ P (MA.actA P (b j * (u j).prod) f ρ) q :=
  nf_pointwise (mul_pos hP.T_pos hP.T'_pos).le hM (model_nf hP hM h1 h2 hw a).1 (model_nf hP hM h1 h2 hw a).2 s
end Formalism.FourierDecayAlt.P.NormalFormRelations
