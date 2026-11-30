-- Prove2me | solution 1 for GlobalTheory.SgInf.closedSub_groups
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T04:23:38.97958+00:00
-- url     : https://prove2.me/submissions/a5ba1851-4365-48af-8df2-076eedc4f223

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_4e.hex_95.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SymmetricMeasureL2NormEqResolutionL2
import Definitions.hex_03.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactGroupHaarExists
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_af.hex_67.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselSubgroupsClosedUnitaryWCompact
import Theorems.hex_c6.hex_4b.Thm_GlobalTheory_SgInf_isClosedSub_of_closedSubgroup
import Theorems.hex_2e.hex_b4.Thm_Formalism_FourierDecayAlt_P_B2x2_closedG
import Theorems.hex_1d.hex_38.Thm_Formalism_FourierDecayAlt_P_B2x2_closedN
import Theorems.hex_ca.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x3_closedW
import Theorems.hex_95.hex_1b.Thm_Formalism_FourierDecayAlt_P_weyl_subgroup_compact
import Theorems.hex_b9.hex_41.Thm_GlobalTheory_BesselPeriodCompare_closedS


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.SgInf
namespace GlobalTheory.SgInf
theorem _root_.solution : ∀ (k r : ℕ) (z : Fin (2 * r + k + 1) → ℂ), inWb k r z → 0 < Tz k r z →
    IsClosedSub k r (GG k r) ∧ IsClosedSub k r (Nset k r) ∧ IsClosedSub k r (UWset k r z) ∧
      IsClosedSub k r (Sset k r z) ∧ IsCompact (UWset k r z) := by
  intro k r z hz hT
  have cG : Formalism.FourierDecayAlt.B2.IsClosedSubgroup (GG k r) := Formalism.FourierDecayAlt.P.B2x2.closedG k r
  have cN : Formalism.FourierDecayAlt.B2.IsClosedSubgroup (Nset k r) := Formalism.FourierDecayAlt.P.B2x2.closedN k r
  have cW : Formalism.FourierDecayAlt.B2.IsClosedSubgroup (UWset k r z) := Formalism.FourierDecayAlt.P.B2x3.closedW k r z
  have sN : Nset k r ⊆ GG k r := fun g hg => hg.1
  have sW : UWset k r z ⊆ GG k r := fun g hg => hg.1
  have sS : Sset k r z ⊆ GG k r := by
    rintro s ⟨h, hh, n, hn, rfl⟩
    exact cG.mul_mem _ (sW hh) _ (sN hn)
  exact ⟨isClosedSub_of_closedSubgroup subset_rfl cG, isClosedSub_of_closedSubgroup sN cN,
    isClosedSub_of_closedSubgroup sW cW,
    isClosedSub_of_closedSubgroup sS (GlobalTheory.BesselPeriodCompare.closedS hz),
    Formalism.FourierDecayAlt.P.weyl_subgroup_compact k r z hz hT⟩
end GlobalTheory.SgInf
