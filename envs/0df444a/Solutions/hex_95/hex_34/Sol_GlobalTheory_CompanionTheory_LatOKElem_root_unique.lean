-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LatOKElem.root_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T15:29:42.837072+00:00
-- url     : https://prove2.me/submissions/ad3837cf-c914-40d6-9657-904ca98c1f7e

import Mathlib
import Definitions.hex_77.hex_de.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatCDefs
import Definitions.hex_9a.hex_15.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegerMemLatticeSubBound
import Theorems.hex_2d.hex_3c.Thm_GroundTheory_PAdicHodge_IsAdicSum_neg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory.PAdicHodge Formalism.Per6 DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Lat
open Polynomial
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LatOKElem
variable {R : Type*} [CommRing R]
namespace GlobalTheory.CompanionTheory.LatOKElem
theorem _root_.solution (E : R[X]) (a α β : R) (hα : E.eval α = 0) (hβ : E.eval β = 0)
    (hu : IsUnit (E.derivative.eval a)) (hαa : IsNilpotent (α - a)) (hβa : IsNilpotent (β - a)) :
    α = β := by
  have hδ : IsNilpotent (α - β) := by
    have := (Commute.all (α - a) (-(β - a))).isNilpotent_add hαa hβa.neg
    convert this using 1; ring
  obtain ⟨k, hk⟩ := Polynomial.binomExpansion E β (α - β)
  obtain ⟨z, hz⟩ := Polynomial.evalSubFactor E.derivative β a
  have h0 : (α - β) * (E.derivative.eval a + (z * (β - a) + k * (α - β))) = 0 := by
    have e : β + (α - β) = α := by ring
    rw [e, hα, hβ] at hk
    have e2 : E.derivative.eval β = E.derivative.eval a + z * (β - a) := by rw [← hz]; ring
    rw [e2] at hk
    linear_combination -hk
  have hn : IsNilpotent (z * (β - a) + k * (α - β)) :=
    (Commute.all _ _).isNilpotent_add ((Commute.all _ _).isNilpotent_mul_left hβa)
      ((Commute.all _ _).isNilpotent_mul_left hδ)
  have hU : IsUnit (E.derivative.eval a + (z * (β - a) + k * (α - β))) :=
    hn.isUnit_add_left_of_commute hu (Commute.all _ _)
  exact sub_eq_zero.1 ((hU.mul_left_eq_zero).1 h0)
end GlobalTheory.CompanionTheory.LatOKElem
