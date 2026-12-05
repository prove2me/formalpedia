-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CatPrism.chain_bot
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:03:20.243358+00:00
-- url     : https://prove2.me/submissions/0a96175c-a3fd-4bd2-bab4-6e91ad87f232

import Mathlib
import Definitions.hex_bd.hex_5f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalSystemQuotients_ModFSW
import Definitions.hex_1d.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PullEqOfNatTrans
import Theorems.hex_9d.hex_01.Thm_GlobalTheory_CompanionTheory_CatPrism_cyl_bot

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
open CategoryTheory CrystallineSemistableComparison
open GlobalTheory.CatH (face toLast)
universe w w' v u v' u'
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CatPrism
variable {R R' : Type} [CommRing R] [CommRing R'] {σ : R →+* R'} {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
  {F : C ⥤ ModuleCat.{w} R} {F' : C' ⥤ ModuleCat.{w'} R'}
variable {n p : ℕ}
variable (m₂ : CH.Mor F F' σ) {G₁ : C' ⥤ C} (α : G₁ ⟶ m₂.G)
theorem solution {G₁ G₂ : C' ⥤ C} (α : G₁ ⟶ G₂) (s : ComposableArrows C' n) :
    chain α (monotone_const : Monotone fun _ : Fin (n + 1) => (0 : Fin 2)) monotone_id s = s ⋙ G₁ := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun x y g => ?_
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  refine Eq.trans ?_ (cyl_bot α (s.map g)).symm
  change (cyl α).map (X := ((0 : Fin 2), s.obj x)) (Y := ((0 : Fin 2), s.obj y)) (_, s.map _) = _
  congr 1
