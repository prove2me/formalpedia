-- Prove2me | solution 1 for GlobalTheory.AdSpan.Refock.lineAt_reW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T02:01:21.586008+00:00
-- url     : https://prove2.me/submissions/8c1c5fe8-c565-44fa-8492-47a2511a6200

import Mathlib
import Definitions.hex_22.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RevPosRevPos
import Definitions.hex_2a.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsInverseChart
import Definitions.hex_c8.hex_76.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HasDerivAtZeroAndIsTheta
import Definitions.hex_30.hex_87.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_InfFam
import Definitions.hex_44.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockPolynomialVectorsReframeSource
import Theorems.hex_35.hex_2b.Thm_GlobalTheory_AdSpan_Refock_compAt_reW
import Theorems.hex_7d.hex_fb.Thm_GlobalTheory_AdSpan_Refock_finPart_reW
import Theorems.hex_fd.hex_5a.Thm_GlobalTheory_AdSpan_Refock_tauFrame_mul_tauFrameInv
import Theorems.hex_83.hex_e2.Thm_GlobalTheory_AdSpan_Refock_continuous_reW
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul
import Theorems.hex_1c.hex_25.Thm_GlobalTheory_RealLineAt_lineAt_unique
import Theorems.hex_0e.hex_f2.Thm_GlobalTheory_WeilVacMove_isLineAt_lineAt
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker GlobalTheory.AdSpan
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.AdSpan GlobalTheory.AdSpan.Refock
variable {D : D7} {S T : HSp D} (b : Module.Basis (Fin S.rank) D.host.E S.V)
namespace GlobalTheory.AdSpan.Refock
theorem _root_.solution {θ : InfFam D} (hθ : IsInfFam θ) (τ : D.what₂.Tau) (z : Matrix (Fin T.rank) (Fin S.rank) ℂ) (t : ℝ) :
    reW S T b (lineAt θ τ (z * (frP S b).map (tauE D τ)) t) = lineAt θ τ z t := by
  have hL := GlobalTheory.WeilVacMove.isLineAt_lineAt hθ τ (z * (frP S b).map (tauE D τ))
  have key := GlobalTheory.RealLineAt.lineAt_unique D θ hθ T.rank S.rank τ z
    ((reWHom (T := T) b).comp (lineAt θ τ (z * (frP S b).map (tauE D τ)))) (lineAt θ τ z)
    ⟨(continuous_reW b).comp hL.1, fun s => finPart_reW b _ (hL.2.1 s), fun s τ' => ?_⟩
    (GlobalTheory.WeilVacMove.isLineAt_lineAt hθ τ z)
  · exact DFunLike.congr_fun key t
  · refine (compAt_reW b hθ τ' (lineAt θ τ (z * (frP S b).map (tauE D τ)) s)).trans ?_
    rw [hL.2.2 s τ']
    split_ifs
    · subst τ'
      rw [Matrix.smul_mul, Matrix.mul_assoc, tauFrame_mul_tauFrameInv, Matrix.mul_one]
    · exact Matrix.zero_mul _
end GlobalTheory.AdSpan.Refock
