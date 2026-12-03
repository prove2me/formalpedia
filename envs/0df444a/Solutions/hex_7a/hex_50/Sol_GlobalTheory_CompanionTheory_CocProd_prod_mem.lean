-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CocProd.prod_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T06:50:27.524171+00:00
-- url     : https://prove2.me/submissions/8f4a2e02-d574-4e02-9d0c-7468a89671da

import Mathlib
import Definitions.hex_b9.hex_fd.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_DpZeroRight
import Definitions.hex_c0.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DFormMem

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
theorem _root_.solution {Fil : ℤ → IdF Φ.A} (hF : IsFil Φ Fil) {T : C} {j : ℕ} (f : Fin j → Φ.A.obj T)
    (hf : ∀ k, f k ∈ (Fil ((1 : ℕ) : ℤ)).S T) {q : ℕ} {x : Φ.A.obj T} (hx : x ∈ (Fil (q : ℤ)).S T) :
    (∏ k, f k) * x ∈ (Fil ((j + q : ℕ) : ℤ)).S T := by
  induction j with
  | zero =>
    simpa using hx
  | succ j ih =>
    rw [Fin.prod_univ_succ, mul_assoc]
    have := hF.mul 1 (j + q) T (hf 0) (ih (fun k => f k.succ) (fun k => hf k.succ))
    have e : 1 + (j + q) = j + 1 + q := by omega
    rwa [e] at this
end GlobalTheory.CompanionTheory.CocProd
