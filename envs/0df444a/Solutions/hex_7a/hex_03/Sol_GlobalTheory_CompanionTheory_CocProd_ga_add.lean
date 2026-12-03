-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CocProd.ga_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T07:07:41.477856+00:00
-- url     : https://prove2.me/submissions/c540aa4b-f97d-4f18-b9ea-e16466ba4428

import Mathlib
import Definitions.hex_b9.hex_fd.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_DpZeroRight
import Definitions.hex_c0.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DFormMem
import Theorems.hex_86.hex_10.Thm_GlobalTheory_CompanionTheory_CocProd_a_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory.CatH (face toLast)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CocProd
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {Φ : PDF R C} {d : ℕ}
  (E : Frame Φ d) (σ : ∀ T : C, E.D ⟶ T)
namespace GlobalTheory.CompanionTheory.CocProd
theorem _root_.solution (i : Fin d) {n : ℕ} (s : ComposableArrows C n) (p q r : Fin (n + 1)) (h : p ≤ q) (h' : q ≤ r) :
    ga E σ i s p r (h.trans h') = ga E σ i s p q h + ga E σ i s q r h' := by
  unfold ga
  have e : s.map (homOfLE (h.trans h')) = s.map (homOfLE h) ≫ s.map (homOfLE h') := by
    rw [← s.map_comp]; rfl
  have e2 : s.map (homOfLE (Fin.le_last q)) = s.map (homOfLE h') ≫ s.map (homOfLE (Fin.le_last r)) := by
    rw [← s.map_comp]; rfl
  rw [e, a_comp, map_add, e2, Functor.map_comp]
  rfl
end GlobalTheory.CompanionTheory.CocProd
