-- Prove2me | solution 1 for GlobalTheory.VacuumScalar.exists_solution
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T06:45:13.691268+00:00
-- url     : https://prove2.me/submissions/f90f5e97-621a-4f24-8fef-bd318354d34c

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_cb.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLatticeOfAdelicPoint
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_6d.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryHeckeCharacterValues
import Definitions.hex_ec.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmFiniteAdeleIntegralSeparatedComplete
import Definitions.hex_41.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_WeilRepresentationVacuumSignInertPlacesStatement
import Definitions.hex_f6.hex_64.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaTranslationIntertwinerUnitaryStatement
import Definitions.hex_8f.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaSpaceSelfDualPairAtMostLineStatement
import Definitions.hex_20.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsHalfIdem
import Definitions.hex_e3.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_WeilOperatorConjHeisenbergMovedLatticeStatement
import Definitions.hex_5a.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaLatticeAgreeOfTrivialAtPrimeStatement
import Definitions.hex_c5.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_OneSubSmulPeirceCut
import Definitions.hex_da.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddnessConditionHolds
import Theorems.hex_19.hex_67.Thm_GlobalTheory_VacuumScalar_zeroAt_det
import Theorems.hex_20.hex_ff.Thm_GlobalTheory_VacuumScalar_det_cutG
import Theorems.hex_7c.hex_ba.Thm_GlobalTheory_NormSum_VacMove_det_norm
import Theorems.hex_c3.hex_e3.Thm_GlobalTheory_NormSum_VacMove_zeroAt_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
open GlobalTheory GlobalTheory.VacuumScalar
open GlobalTheory.NormSum.VacMove
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} {N N' : ℕ}
namespace GlobalTheory.VacuumScalar
theorem _root_.solution {ε : AE D} (a1 : ε * ε = ε) (a2 : ε * sgA D ε = 0) (h1 : (ε + sgA D ε) * (ε + sgA D ε) = ε + sgA D ε)
    (h2 : sgA D (ε + sgA D ε) = ε + sgA D ε) (g : GA D N) :
    ∃ x : (AE D)ˣ, x = Matrix.GeneralLinearGroup.det ((cutG _ h1 h2 g : GA D N) : GL (Fin N) (AE D)) * sgU D x ∧
      (∀ q : ℕ, q.Prime → ZeroAt D q (ε + sgA D ε) → ZeroAt D q ((x : AE D) - 1)) ∧
      ∀ q : ℕ, q.Prime → TrivAt D q (g : GL (Fin N) (AE D)) → ZeroAt D q ((x : AE D) - 1) := by
  have hn := det_norm D g
  set d : AE D := ((Matrix.GeneralLinearGroup.det (g : GL (Fin N) (AE D)) : (AE D)ˣ) : AE D) with hdef
  have hx : ((1 - ε) + ε * d) * ((1 - ε) + ε * sgA D d) = 1 := by
    linear_combination (1 - d - sgA D d + d * sgA D d) * a1 + ε * hn
  refine ⟨⟨_, _, hx, by rw [mul_comm, hx]⟩, Units.ext ?_, fun q hq h => ?_, fun q hq h => ?_⟩
  · rw [Units.val_mul, det_cutG, ← hdef]
    have a3 : sgA D ε * sgA D ε = sgA D ε := by rw [← map_mul, a1]
    change (1 - ε) + ε * d = _ * sgA D ((1 - ε) + ε * d)
    rw [map_add, map_mul, map_sub, map_one]
    linear_combination (-(1 - d - sgA D d + d * sgA D d)) * (a3 + a2) - sgA D ε * hn
  · convert zeroAt_mul D hq h (ε * (d - 1)) using 1
    change (1 - ε) + ε * d - 1 = _
    linear_combination (1 - d) * (a1 + a2)
  · convert zeroAt_mul D hq (zeroAt_det hq h) ε using 1
    change (1 - ε) + ε * d - 1 = (d - 1) * ε
    ring
end GlobalTheory.VacuumScalar
