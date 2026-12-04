-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.OntoFirstChernCocycle.W_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T14:13:30.680174+00:00
-- url     : https://prove2.me/submissions/54126425-54c0-4618-9e41-fdb5eec8f68c

import Mathlib
import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_b3.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeLiftRatioMemIdeal
import Definitions.hex_e9.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsConeLift
import Definitions.hex_38.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PderivComp1PtZeroEqZero
import Definitions.hex_bd.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedLogCocycleD
import Theorems.hex_39.hex_57.Thm_GlobalTheory_CompanionTheory_OntoFirstChernCocycle_compat
import Theorems.hex_5d.hex_c1.Thm_GlobalTheory_CompanionTheory_OntoFirstChernCocycle_J_le
import Theorems.hex_15.hex_bd.Thm_GlobalTheory_CompanionTheory_OntoFirstChernCocycle_hq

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
variable {Cc : Type 1} [Category.{0} Cc] (g : Cc ⥤ Thick (smFun Y q))
variable {g} {D : E.LineData Y}
namespace GlobalTheory.CompanionTheory.OntoFirstChernCocycle
theorem _root_.solution (Λ : CLiftK g D) (e : ∀ c, Pt (g.obj c) ⟶ D.Y) (he : ∀ c, Λ.p c ≫ D.f = e c ≫ D.f)
    (hn : ∀ {c c' : Cc} (φ : c ⟶ c'), qm (g.map φ) ≫ e c = e c') (t : ∀ c, ((HH g).obj c)ˣ)
    (ht : ∀ c, Ideal.Quotient.mk (g.obj c).J (show (g.obj c).B from (t c : (HH g).obj c)) =
      gam (g.obj c) (D.u _ _ (he c) : Γ(Pt (g.obj c), ⊤))) {c c' : Cc} (φ : c ⟶ c') :
    ((tw (fun φ => wΛ Λ φ) t φ : ((HH g).obj c')ˣ) : (HH g).obj c') - 1 ∈ (a1 g).S c' :=
  J_le g c' (compat D (g.map φ) (Λ.p c) (e c) (Λ.p c') (e c') (he c) (he c') (hq Λ φ) (hn φ) (Λ.w φ) (t c) (t c')
    (Λ.hw φ (hq Λ φ)) (ht c) (ht c'))
end GlobalTheory.CompanionTheory.OntoFirstChernCocycle
