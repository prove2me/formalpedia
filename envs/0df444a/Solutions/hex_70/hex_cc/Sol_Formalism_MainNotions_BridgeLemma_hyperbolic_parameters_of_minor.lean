-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.hyperbolic_parameters_of_minor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T12:26:08.369649+00:00
-- url     : https://prove2.me/submissions/8319a0ea-b211-4983-8153-14886b93a9a4

import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_61.hex_1b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BranchingAndRankConstants
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_e7.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CfgTopFalseIff
import Definitions.hex_da.hex_5e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SettingConstruction
import Definitions.hex_f7.hex_64.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_LatticeSumBounds
import Definitions.hex_0c.hex_ee.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ParabolicSumAdmissibleOfParabolic
import Definitions.hex_3e.hex_0d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_AbsPointwiseMonoConstant
import Definitions.hex_64.hex_0e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyStatementOfItemsFourSeven
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.QuantumDeterminants Formalism.HermitianLatticeCounting.LatticeSumBounds
open scoped InnerProductSpace
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution {k r : ℕ} (T T' : ℝ) (z z' : Fin (2 * r + k + 1) → ℂ) (γ : MatKR k r) (hT : 0 < T) (hT' : 0 < T')
    (hz : Tz k r z = T) (hz' : Tz k r z' = T') (hD : DminN z z' γ r ≠ 0) (hG : 0 < Gf k r z z' γ) :
    0 < shV T T' z z' γ ∧ 0 ≤ chV T T' z z' γ ∧ chV T T' z z' γ ^ 2 = shV T T' z z' γ ^ 2 + 1 ∧
      Gf k r z z' γ = T * T' * ‖DminN z z' γ r‖ ^ 2 * shV T T' z z' γ ^ 2 := by
  have hDe : DminN z z' γ r = Dmin k r z z' γ ⟨r, by omega⟩ := by
    unfold DminN; rw [dif_pos (by omega)]
  have hd : 0 < ‖DminN z z' γ r‖ := norm_pos_iff.2 hD
  have hTT : 0 < T * T' := mul_pos hT hT'
  have hch2 : chV T T' z z' γ ^ 2 =
      ‖Dmin k r z z' γ (Fin.last (r + 1))‖ ^ 2 / (‖DminN z z' γ r‖ ^ 2 * (T * T')) := by
    unfold chV zeta
    rw [← hDe, norm_div, div_pow, div_pow, Real.sq_sqrt hTT.le, div_div]
  have hGe : Gf k r z z' γ = ‖Dmin k r z z' γ (Fin.last (r + 1))‖ ^ 2 - T * T' * ‖DminN z z' γ r‖ ^ 2 := by
    unfold Gf
    rw [hz, hz', ← hDe, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  have h1 : chV T T' z z' γ ^ 2 - 1 = Gf k r z z' γ / (T * T' * ‖DminN z z' γ r‖ ^ 2) := by
    rw [hch2, hGe]; field_simp
  have hpos : 0 < chV T T' z z' γ ^ 2 - 1 := by rw [h1]; positivity
  have hsh2 : shV T T' z z' γ ^ 2 = chV T T' z z' γ ^ 2 - 1 := by
    unfold shV; rw [Real.sq_sqrt hpos.le]
  refine ⟨by unfold shV; exact Real.sqrt_pos.2 hpos, by unfold chV; positivity, by rw [hsh2]; ring, ?_⟩
  rw [hsh2, h1]; field_simp
end Formalism.MainNotions.BridgeLemma
