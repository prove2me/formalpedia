-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.OntoFirstChernCocycle.tau_ev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T14:13:37.922182+00:00
-- url     : https://prove2.me/submissions/e26cef94-5f3e-4ca5-92ee-9587539914a7

import Mathlib
import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_b3.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeLiftRatioMemIdeal
import Definitions.hex_e9.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsConeLift
import Definitions.hex_38.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PderivComp1PtZeroEqZero
import Definitions.hex_bd.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedLogCocycleD
import Theorems.hex_9e.hex_44.Thm_GlobalTheory_CompanionTheory_OntoFirstChernCocycle_ev_eq
import Theorems.hex_1d.hex_f9.Thm_CrystallineSemistableComparison_Auxff_assoc
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul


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
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Onto CrystallineSemistableComparison.HT GlobalTheory.CompanionTheory.ConeUnit
open GlobalTheory.CatH (face toLast)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.OntoFirstChernCocycle
variable {K : Type} [CommRing K] {Y : Scheme.{0}} {q : Y ⟶ Spec (CommRingCat.of K)}
namespace GlobalTheory.CompanionTheory.OntoFirstChernCocycle
theorem _root_.solution (D : E.LineData Y) {T : Thick (smFun Y q)} {V : Y.Opens} (h : InU V T) (p : Pt T ⟶ D.Y)
    (a a' : (V : Scheme.{0}) ⟶ D.Y) (haa : a ≫ D.f = a' ≫ D.f) (hp : p ≫ D.f = (lf T h ≫ a) ≫ D.f)
    (hp' : p ≫ D.f = (lf T h ≫ a') ≫ D.f) (t t' : T.Bˣ)
    (ht : Ideal.Quotient.mk T.J (t : T.B) = gam T (D.u p (lf T h ≫ a) hp : Γ(Pt T, ⊤)))
    (ht' : Ideal.Quotient.mk T.J (t' : T.B) = gam T (D.u p (lf T h ≫ a') hp' : Γ(Pt T, ⊤)))
    (u : Γ(Y, V)) (hu : V.topIso.inv.hom u = (D.u a a' haa : Γ((V : Scheme.{0}), ⊤))) :
    Ideal.Quotient.mk T.J (t : T.B) * ev T h u = Ideal.Quotient.mk T.J (t' : T.B) := by
  have h2 : (lf T h ≫ a) ≫ D.f = (lf T h ≫ a') ≫ D.f := by rw [Category.assoc, Category.assoc, haa]
  have coc := D.coc p (lf T h ≫ a) (lf T h ≫ a') hp h2
  have nat := D.nat (lf T h) a a' haa
  rw [ev_eq, hu, ht, ht', ← congrArg Units.val coc, Units.val_mul, map_mul, nat]
  rfl
end GlobalTheory.CompanionTheory.OntoFirstChernCocycle
