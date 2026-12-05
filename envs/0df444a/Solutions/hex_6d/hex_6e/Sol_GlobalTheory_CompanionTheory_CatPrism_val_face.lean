-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CatPrism.val_face
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:11:30.13602+00:00
-- url     : https://prove2.me/submissions/f6e64aad-6485-4be9-9349-5ea4f7363b4a

import Mathlib
import Definitions.hex_bd.hex_5f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalSystemQuotients_ModFSW
import Definitions.hex_1d.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PullEqOfNatTrans
import Theorems.hex_72.hex_46.Thm_GlobalTheory_CompanionTheory_CatPrism_cyl_top
import Theorems.hex_53.hex_52.Thm_GlobalTheory_CompanionTheory_CatPrism_map_map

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
theorem solution (s : ComposableArrows C' (n + 1)) (f : CH.Cn F p) (j : Fin (n + 2)) {a : Fin (p + 1) → Fin 2}
    {t : Fin (p + 1) → Fin (n + 1)} (ha : Monotone a) (ht : Monotone t) :
    (F'.map (toLast j s)).hom (val m₂ α (face j s) f ha ht) =
      val m₂ α s f ha ((Fin.strictMono_succAbove j).monotone.comp ht) := by
  have e : (cyl α).map (up (face j s) (a (Fin.last p)) (t (Fin.last p))) ≫ m₂.G.map (toLast j s) =
      (cyl α).map (up s (a (Fin.last p)) (j.succAbove (t (Fin.last p)))) := by
    rw [cyl_top α, ← Functor.map_comp]
    congr 1
    refine Prod.ext (Subsingleton.elim _ _) ?_
    change s.map _ ≫ s.map _ = s.map _
    rw [← s.map_comp]; rfl
  unfold val
  rw [← m₂.nat]
  exact congrArg (m₂.τ _) ((map_map F _ _ _).trans
    (congrArg (fun q => (F.map q).hom (f (chain α ha ht (face j s)))) e))
