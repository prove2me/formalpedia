-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CatPrism.hd_eq
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:13:11.017924+00:00
-- url     : https://prove2.me/submissions/0d0dc3d2-1247-4503-9a25-5c57bb1f9b29

import Mathlib
import Definitions.hex_bd.hex_5f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalSystemQuotients_ModFSW
import Definitions.hex_1d.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PullEqOfNatTrans
import Theorems.hex_61.hex_bd.Thm_GlobalTheory_CompanionTheory_CatPrism_pa_diag
import Theorems.hex_78.hex_98.Thm_GlobalTheory_CompanionTheory_CatPrism_pa_first
import Theorems.hex_ff.hex_11.Thm_GlobalTheory_CompanionTheory_CatPrism_predAbove_last_comp_succAbove_id
import Theorems.hex_d2.hex_4d.Thm_GlobalTheory_CompanionTheory_CatPrism_prism_last_comp_succAbove_zero
import Theorems.hex_1e.hex_d5.Thm_GlobalTheory_CompanionTheory_CatPrism_prism_tele
import Theorems.hex_f7.hex_c6.Thm_GlobalTheory_CompanionTheory_CatPrism_pt_diag
import Theorems.hex_e3.hex_fa.Thm_GlobalTheory_CompanionTheory_CatPrism_pt_first
import Theorems.hex_17.hex_f4.Thm_GlobalTheory_CompanionTheory_CatPrism_val_bot
import Theorems.hex_db.hex_8c.Thm_GlobalTheory_CompanionTheory_CatPrism_val_congr
import Theorems.hex_7a.hex_aa.Thm_GlobalTheory_CompanionTheory_CatPrism_val_d
import Theorems.hex_18.hex_e9.Thm_GlobalTheory_CompanionTheory_CatPrism_val_top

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
theorem solution (m₁ : CH.Mor F F' σ) (α : m₁.G ⟶ m₂.G)
    (hτ : ∀ (T : C') (x : F.obj (m₁.G.obj T)), m₂.τ T ((F.map (α.app T)).hom x) = m₁.τ T x)
    (s : ComposableArrows C' n) (f : CH.Cn F n) :
    htpy m₂ α n (CH.d F n f) s = m₂.pullC n f s - m₁.pullC n f s +
      ∑ i : Fin (n + 1), ∑ l : Fin n, (-1 : ℤ) ^ (i : ℕ) • (-1 : ℤ) ^ (skip i l : ℕ) • xv m₂ α s f i (skip i l) := by
  have h0 : htpy m₂ α n (CH.d F n f) s = ∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) •
      ∑ k : Fin (n + 2), (-1 : ℤ) ^ (k : ℕ) • xv m₂ α s f i k :=
    Finset.sum_congr rfl fun i _ => congrArg _ (val_d m₂ α s f _ _)
  rw [h0, prism_tele n (xv m₂ α s f) fun i => val_congr m₂ α s f _ _ _ _ (pa_diag i) (pt_diag i)]
  congr 2
  · exact (val_congr m₂ α s f _ _ monotone_const monotone_id pa_first pt_first).trans (val_top m₂ α s f)
  · exact (val_congr m₂ α s f _ _ monotone_const monotone_id prism_last_comp_succAbove_zero predAbove_last_comp_succAbove_id).trans (val_bot m₂ m₁ α hτ s f)
