-- Prove2me | solution 1 for GlobalTheory.GrPolys.monic_deg_equiv_card
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T04:41:55.995653+00:00
-- url     : https://prove2.me/submissions/3cda573d-01bd-4637-a0f6-356d23859915

import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_13.hex_d4.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GreenRegularCharacters_7e37b0d3a96055e0
import Definitions.hex_8d.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NcardMonicNatDegreeCoeffZeroNeZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.GLq GlobalTheory.Published Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
open GlobalTheory GlobalTheory.GrPolys
namespace GlobalTheory.GrPolys
theorem _root_.solution (g : ℕ) [Fact g.Prime] (n : ℕ) :
    Set.ncard {f : (ZMod g)[X] | f.Monic ∧ f.natDegree = n} = g ^ n ∧
      Set.Finite {f : (ZMod g)[X] | f.Monic ∧ f.natDegree = n} := by
  have e : {f : (ZMod g)[X] | f.Monic ∧ f.natDegree = n} ≃ (Fin n → ZMod g) :=
    (monicEquivDegreeLT n).trans (degreeLTEquiv (ZMod g) n).toEquiv
  refine ⟨?_, ?_⟩
  · rw [← Nat.card_coe_set_eq, Nat.card_congr e, Nat.card_eq_fintype_card,
      Fintype.card_fun, ZMod.card, Fintype.card_fin]
  · haveI : Finite {f : (ZMod g)[X] | f.Monic ∧ f.natDegree = n} := Finite.of_equiv _ e.symm
    exact Set.toFinite _
end GlobalTheory.GrPolys
