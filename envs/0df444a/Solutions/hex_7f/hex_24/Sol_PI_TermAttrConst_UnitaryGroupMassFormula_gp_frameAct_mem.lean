-- Prove2me | solution 1 for PI.TermAttrConst.UnitaryGroupMassFormula.gp_frameAct_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T15:43:32.130764+00:00
-- url     : https://prove2.me/submissions/ba97b6a1-559a-4263-aa56-dd5d82862950

import Mathlib
import Definitions.hex_ba.hex_e5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermAttractorConstant_GpMfixLeU
import Definitions.hex_2e.hex_e1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermAttractorConstant_GpMfixMapLoc
import Theorems.hex_20.hex_95.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_gp_e_mem
import Theorems.hex_dc.hex_db.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_frame_castSucc
import Theorems.hex_e6.hex_bb.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_frame_last
import Theorems.hex_4e.hex_5e.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_gp_le_locP
import Theorems.hex_8d.hex_67.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_locP_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
set_option linter.style.haveILetI false
open PI PI.TermAttrConst PI.TermAttrConst.UnitaryGroupMassFormula
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef PI.DCRelEquiv PI.DCRelEquiv.UnitaryGroupMassFormula
  IsDedekindDomain
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
  {Λ : Submodule (𝓞 E) S.V}
namespace PI.TermAttrConst.UnitaryGroupMassFormula
theorem _root_.solution (P : HeightOneSpectrum (𝓞 E)) (g : ℕ) {F : LFlag S r T} (hl : IsLift Λ F)
    (hc : IsFixedConv Λ g F) (hP : (g : 𝓞 E) ∈ P.asIdeal)
    (ξ : Matrix (Fin (r + 1)) (Fin (r + 1)) (𝓞 E)) (b : Fin (r + 1)) :
    (haveI := P.isPrime; frameAct (frame F) ξ b ∈ Formalism.HermitianLatticesTheory.localization₂ P.asIdeal (gpMfix Λ F)) := by
  haveI := P.isPrime
  unfold frameAct
  refine Submodule.sum_mem _ fun a _ => ?_
  have e : ((ξ a b : 𝓞 E) : E) • frame F a = ξ a b • frame F a := (gp_osmul _ _).symm
  rw [e]
  refine Submodule.smul_mem _ _ ?_
  induction a using Fin.lastCases with
  | last =>
    rw [frame_last]
    refine gp_le_locP _ _ (Submodule.subset_span (Set.mem_union_right _ ?_))
    rw [Set.mem_singleton_iff, hl.2]
  | cast i =>
    rw [frame_castSucc]
    exact locP_mono _ (show XLam Λ F ≤ gpMfix Λ F from fun v hv => Submodule.subset_span
      (Set.mem_union_left _ hv)) (gp_e_mem P g hc hP i)
end PI.TermAttrConst.UnitaryGroupMassFormula
