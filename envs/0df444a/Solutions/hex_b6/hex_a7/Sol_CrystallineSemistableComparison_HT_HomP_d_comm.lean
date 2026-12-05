-- Prove2me | solution 1 for CrystallineSemistableComparison.HT.HomP.d_comm
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:57:33.701414+00:00
-- url     : https://prove2.me/submissions/4767707f-e185-4817-a24f-ac310e980022

import Mathlib
import Definitions.hex_58.hex_0f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_SmulMorPull
import Definitions.hex_a5.hex_3e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_NmAMem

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
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris DividedPowers
open CrystallineSemistableComparison CrystallineSemistableComparison.HT CrystallineSemistableComparison.HT.HomP
open Pb
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
  {Y : CB l K} {m m' : ℕ} {L : Lv Y m} {L' : Lv Y m'} {sΛ : Y.Λ →+* Y.Λ} {sn : ∀ n, Y.R n →+* Y.R n}
  {sC : ℂ_[l] →+* ℂ_[l]} {c : ℂ_[l]} (h : LHom L L' sΛ sn sC c) {M N : Model l K} (u : M.X ⟶ N.X) (hu : u ≫ N.p = M.p)
variable {n : ℕ} (mm : GlobalTheory.LogCris.Mor (Y.L N n) (Y.L M n) (sn n))
  (hpt : ∀ (B₀ : CommRingCat.{0}) (y : (Y.L M n).Pt.obj B₀), (mm.pt.app B₀ y).1.2 = (show Spec B₀ ⟶ M.X from y.1.2) ≫ u)
theorem solution (x : Y.R n) (a : L.A) (e : (L.d n).ρ x = Ideal.Quotient.mk _ a) : (L'.d n).ρ (sn n x) = Ideal.Quotient.mk _ (h.sA a) := by
  obtain ⟨b, rfl⟩ := Y.c_surj n x
  rw [L.d_lam] at e
  rw [h.cris, L'.d_lam, ← h.lam]
  exact congrArg (lnMap h.sA l (le_refl n)) e
