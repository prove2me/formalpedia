-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.QredFlat.prj_B
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:13:51.483094+00:00
-- url     : https://prove2.me/submissions/7cf6771c-47d5-43d7-818d-e2d6cf10c74b

import Mathlib
import Definitions.hex_bd.hex_5f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalSystemQuotients_ModFSW
import Definitions.hex_c0.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuotientReductionBijectiveOfFlat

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
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Ls CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.LsG
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.QredFlat
variable {W : Type} [CommRing W]
variable {l : ℕ}
theorem solution (K : Cx.{1} W) (b j : ℕ) (v : K.X j) (hv : v ∈ K.B j) : (prj l K b).f j v ∈ (quo l K b).B j := by
  cases j with
  | zero =>
    have h : v = 0 := hv
    rw [h, map_zero]
    exact Submodule.zero_mem _
  | succ j =>
    obtain ⟨g, rfl⟩ := hv
    exact ⟨(prj l K b).f j g, (prj l K b).comm j g⟩
