-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.QredFlat.redg_B
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:24:31.896297+00:00
-- url     : https://prove2.me/submissions/4ecccb94-8003-47cc-b485-787403ddae24

import Mathlib
import Definitions.hex_bd.hex_5f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalSystemQuotients_ModFSW
import Definitions.hex_c0.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuotientReductionBijectiveOfFlat
import Theorems.hex_46.hex_ce.Thm_GlobalTheory_CompanionTheory_QredFlat_mem_lp
import Theorems.hex_0e.hex_12.Thm_GlobalTheory_CompanionTheory_QredFlat_redg_surj
import Theorems.hex_eb.hex_a3.Thm_GlobalTheory_CompanionTheory_QredFlat_redg_zero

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
theorem solution (L : Cx.{1} W) {b m : ℕ} (h : b ≤ m) (j : ℕ) (w : (quo l L m).X j)
    (hw : (redg l L h).f j w ∈ (quo l L b).B j) :
    ∃ t : Sh (quo l L m) j, ∃ s : (quo l L m).X j, ((l : W) ^ b) • s = w - sdL (quo l L m) j t := by
  cases j with
  | zero =>
    obtain ⟨s, hs⟩ := mem_lp.1 ((redg_zero L h 0 w).1 hw)
    exact ⟨PUnit.unit, s, by rw [hs]; exact (sub_zero w).symm⟩
  | succ j =>
    obtain ⟨g, hg⟩ := hw
    obtain ⟨g', rfl⟩ := redg_surj (l := l) L h j g
    have hg' : (quo l L b).d j ((redg l L h).f j g') = (redg l L h).f (j + 1) w := hg
    have h0 : (redg l L h).f (j + 1) (w - (quo l L m).d j g') = 0 := by
      rw [map_sub, ← (redg l L h).comm, hg', sub_self]
    obtain ⟨s, hs⟩ := mem_lp.1 ((redg_zero L h (j + 1) _).1 h0)
    exact ⟨g', s, hs⟩
