-- Prove2me | solution 1 for GlobalTheory.ExpFrame.GLInhab.oneVec_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:58:24.364496+00:00
-- url     : https://prove2.me/submissions/69e27215-b481-4a11-a982-93aaca228085

import Definitions.hex_20.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBlockOfOccurs
import Definitions.hex_43.hex_2e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ChebotarevDegreeOneIffCheb_897d6ff5a2cb8115
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_cf.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrameOkEig

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.DIV GlobalTheory.ExpFrame Formalism.CohomologicalDescent.DepthNonnegative Formalism.CohomologicalDescent.LogSmallConstantBounds Formalism.CohomologicalDescent.ShortWeightBounds Formalism.CohomologicalDescent.LD Formalism.RankGapBounds.FormsTensorLocalization
open GlobalTheory GlobalTheory.ExpFrame GlobalTheory.ExpFrame.GLInhab
variable (l : ℕ) [Fact l.Prime] (N : ℕ)
namespace GlobalTheory.ExpFrame.GLInhab
theorem _root_.solution : oneVec l N ≠ 0 := by
  intro h
  have h2 := congrArg (PiTensorProduct.subsingletonEquiv (R := PadicAlgCl l)
    (s := fun _ : Unit => Formalism.GradedWeylDivisibility.dualWeyl (PadicAlgCl l) N N (res N (fun _ : ℕ => 0))) ()) h
  rw [oneVec, PiTensorProduct.subsingletonEquiv_apply_tprod, map_zero] at h2
  exact one_ne_zero (congrArg Subtype.val h2)
end GlobalTheory.ExpFrame.GLInhab
