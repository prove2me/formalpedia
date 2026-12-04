-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PolySes.dX_nat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T19:07:58.508877+00:00
-- url     : https://prove2.me/submissions/b934b5e8-ac54-42f5-8b3e-c801c0ecec66

import Mathlib
import Definitions.hex_cd.hex_3d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalisationLadders_CriterionTruncation
import Definitions.hex_6d.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiltrationCriticalComparisonMap
import Theorems.hex_73.hex_88.Thm_GlobalTheory_CompanionTheory_PolySes_sh_tr
import Theorems.hex_cd.hex_6f.Thm_GlobalTheory_CompanionTheory_PolySes_ev_tr
import Theorems.hex_4d.hex_8b.Thm_GlobalTheory_CompanionTheory_PolySes_sqMap_val
import Theorems.hex_58.hex_0e.Thm_GlobalTheory_CompanionTheory_PolySes_dX_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
noncomputable section
open CategoryTheory CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PolySes
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {Φ : PDF R C}
variable (Q : Poly Φ) {a b : ℤ → IdF Φ.A} {r : ℤ}
namespace GlobalTheory.CompanionTheory.PolySes
theorem _root_.solution {d : ℕ} {E : Frame Φ (d + 1)} (h₁ : Q.Crit a r) (h₂ : Q.Crit a (r - 1)) (h₃ : Q.Crit b r)
    (h₄ : Q.Crit b (r - 1)) {X Y : Pt E} (φ : X.T ⟶ Y.T) (z : sqM (a r) (b r) (Q.P X.T)) :
    dX Q h₁ h₂ h₃ h₄ Y.T (sqMap (a r) (b r) (Cut.Pmap Q φ) z) =
      sqMap (a (r - 1)) (b (r - 1)) (Cut.Pmap Q φ) (dX Q h₁ h₂ h₃ h₄ X.T z) := by
  obtain ⟨c, hm, hc⟩ := exists_rep Q _ _ z
  have key : ∀ c : ℕ →₀ Φ.A.obj X.T, (Φ.A.map (Cut.Pmap Q φ)).hom (ev Q X.T c) =
      ev Q Y.T (tr φ (E.τ 0 (X.s ≫ φ) Y.s) c) := fun c =>
    ev_tr Q φ (Cut.Pmap Q φ) _ (Cut.Pmap_j Q φ) (E.mem 0 _ _) (Cut.Pmap_X Q φ) c
  refine dX_eq Q h₁ h₂ h₃ h₄ _ _ (tr φ (E.τ 0 (X.s ≫ φ) Y.s) c) ?_ ?_
  · rw [sqMap_val _ _ _ z _ hc, key]
  · have e : dX Q h₁ h₂ h₃ h₄ X.T z = ⟨_, Ideal.mem_map_of_mem _ (ev_sh_mem Q h₁ h₂ hm)⟩ :=
      dX_eq Q h₁ h₂ h₃ h₄ z _ c hc rfl
    rw [e, sqMap_val _ _ _ _ (ev Q X.T (sh c)) rfl, key, sh_tr]
end GlobalTheory.CompanionTheory.PolySes
