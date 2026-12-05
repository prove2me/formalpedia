-- Prove2me | solution 1 for CrystallineSemistableComparison.HT.isFirstChernJ_lift_cocycle
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:31:52.105382+00:00
-- url     : https://prove2.me/submissions/247d908f-919b-4b36-8a0e-eab842782018

import Mathlib
import Definitions.hex_a9.hex_1a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_IsLiftOneSOfLevEqOne
import Definitions.hex_9f.hex_4f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_IsFirstChernJBaseChange
import Definitions.hex_23.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PullTransport
import Definitions.hex_7b.hex_51.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_EtaleChernClassEqKummerClass
import Definitions.hex_3f.hex_d4.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ForE
import Definitions.hex_d4.hex_c3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_FirstChernRestrictionCocycle

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris DividedPowers GroundTheory.PAdicHodge Formalism.Per6
open CrystallineSemistableComparison CrystallineSemistableComparison.HT
open CH PAlg
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
variable {O : Type} [CommRing O] {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of O)} {κ : O →+* OC l}
  {C : Type 1} [Category.{0} C] {G : C ⥤ El (PX q κ)} {D : E.LineData X} (n : ℕ)
theorem solution (x : H (B.pdS (B.Lc (B.schFn q) κ false n) ((base l).cris n) 1).fn 2)
    (hx : constant_weight_sum_bound.IsFirstChernClassDividedPower (q := q) (b := B.bs l false n) (ht := rfl) (κ := B.κb κ false n) D ((base l).cris n) (l * n) x)
    (Λ : E.Lift G D) :
    ∃ (z₀ : Cn (GlobalTheory.CompanionTheory.FirstChernComparison.gG false n G ⋙ (B.pdS (B.Lc (B.schFn q) κ false n) ((base l).cris n) 1).fn) 2) (hz₀ : d _ 2 z₀ = 0),
      (∀ s, (show (B.pdS (B.Lc (B.schFn q) κ false n) ((base l).cris n) 1).S _ from z₀ s).1 =
        (GlobalTheory.CompanionTheory.FirstChernComparison.lam false n Λ).coc ((base l).cris n) (l * n) s) ∧
      (cx _).cls z₀ hz₀ = (Mor.restrict (B.pdS (B.Lc (B.schFn q) κ false n) ((base l).cris n) 1).fn
        (GlobalTheory.CompanionTheory.FirstChernComparison.gG false n G)).pull 2 x := by
  exact hx C (GlobalTheory.CompanionTheory.FirstChernComparison.gG false n G) (GlobalTheory.CompanionTheory.FirstChernComparison.lam false n Λ)
