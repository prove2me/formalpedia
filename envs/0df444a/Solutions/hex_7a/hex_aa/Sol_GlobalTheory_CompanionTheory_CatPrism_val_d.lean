-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CatPrism.val_d
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:11:05.642373+00:00
-- url     : https://prove2.me/submissions/aabf23a1-b49f-4b85-9080-0b34e185f6f0

import Mathlib
import Definitions.hex_bd.hex_5f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalSystemQuotients_ModFSW
import Definitions.hex_1d.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PullEqOfNatTrans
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
theorem solution (s : ComposableArrows C' n) (f : CH.Cn F p) {a : Fin (p + 2) → Fin 2} {t : Fin (p + 2) → Fin (n + 1)}
    (ha : Monotone a) (ht : Monotone t) :
    val m₂ α s (CH.d F p f) ha ht = ∑ k : Fin (p + 2), (-1 : ℤ) ^ (k : ℕ) •
      val m₂ α s f (ha.comp (Fin.strictMono_succAbove k).monotone) (ht.comp (Fin.strictMono_succAbove k).monotone) := by
  have e : ∀ k : Fin (p + 2), toLast k (chain α ha ht s) ≫ (cyl α).map (up s (a (Fin.last (p + 1))) (t (Fin.last (p + 1)))) =
      (cyl α).map (up s (a (k.succAbove (Fin.last p))) (t (k.succAbove (Fin.last p)))) := by
    intro k
    change (cyl α).map _ ≫ _ = _
    rw [← Functor.map_comp]
    congr 1
    refine Prod.ext (Subsingleton.elim _ _) ?_
    change s.map _ ≫ s.map _ = s.map _
    rw [← s.map_comp]; rfl
  unfold val
  change m₂.τ _ ((F.map _).hom (∑ k : Fin (p + 2), (-1 : ℤ) ^ (k : ℕ) • (F.map (toLast k (chain α ha ht s))).hom (f (face k (chain α ha ht s))))) = _
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_zsmul, map_zsmul]
  exact congrArg (fun y => (-1 : ℤ) ^ (k : ℕ) • m₂.τ _ y) ((map_map F _ _ _).trans
    (congrArg (fun q => (F.map q).hom (f (face k (chain α ha ht s)))) (e k)))
