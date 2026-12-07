-- Prove2me | solution 1 for PositivityTheory.RgJS.UnitExponent.logNorm_zc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-07T21:50:06.321815+00:00
-- url     : https://prove2.me/submissions/43d6c1ce-0181-4ac4-b8eb-71d07c702fd3

import Definitions.hex_d6.hex_fa.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_AbsoluteRigidity_CauchyLoc
import Definitions.hex_bf.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspRapidDecaySiegelGL
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Definitions.hex_e3.hex_a9.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SubsingletonRankZero
import Definitions.hex_43.hex_97.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_AbsoluteRigidity_AbsoluteCharacterNorms_UnitExponentHolds
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_ab.hex_db.Thm_GlobalTheory_CuspRep_Model_logNorm_infId
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host GlobalTheory.CuspRep Matrix
open PositivityTheory PositivityTheory.RgJS
open PositivityTheory.RgJS.UnitExponent
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
namespace PositivityTheory.RgJS.UnitExponent
theorem _root_.solution (t : ℝ) : GlobalTheory.Mem.Chr.CharModel.logNorm E (zc E t) = (2 * Fintype.card (InfinitePlace E) : ℝ) * t := by
  unfold zc
  rw [Model.logNorm_infId]
  have : ∀ w : InfinitePlace E, 2 * Real.log ‖((expU fun _ : InfinitePlace E => (t : ℂ) : (InfinitePlace E → ℂ)ˣ) :
      InfinitePlace E → ℂ) w‖ = 2 * t := fun w => by
    have e : ((expU fun _ : InfinitePlace E => (t : ℂ) : (InfinitePlace E → ℂ)ˣ) : InfinitePlace E → ℂ) w =
        Complex.exp (t : ℂ) := rfl
    rw [e, Complex.norm_exp, Complex.ofReal_re, Real.log_exp]
  rw [Finset.sum_congr rfl fun w _ => this w, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring
end PositivityTheory.RgJS.UnitExponent
