-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_3_2_9
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T05:22:02.266329+00:00
-- url     : https://prove2.me/submissions/172ad678-7528-45da-9e82-453512a4dd33

import Definitions.hex_17.hex_09.Def_RamanujanLostNotebook_PartI_ch03_ch03Continuants
import Definitions.hex_2c.hex_db.Def_RamanujanLostNotebook_PartI_ch03_ch03Convergent
import Definitions.hex_9c.hex_bb.Def_RamanujanLostNotebook_PartI_ch03_ch03RRConverges
import Definitions.hex_c9.hex_70.Def_RamanujanLostNotebook_PartI_ch03_ch03RRF
import Definitions.hex_df.hex_8b.Def_RamanujanLostNotebook_PartI_ch03_ch03RRReal
import Definitions.hex_14.hex_e4.Def_RamanujanLostNotebook_PartI_ch03_ch03SequenceValue
import Definitions.hex_5d.hex_3d.Def_RNotes_PartI_Chapter03_Entry_3_2_9
import Definitions.hex_22.hex_82.Def_RNotes_PartI_Chapter03_RRConvergentBridge
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_3_2_9`

Title: Fifth-power reciprocity.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 3, Entry 3.2.9, p. 91, eq. (3.2.10).
Follows from: rnote theorem `RNotes.PartI.Chapter03.Entry_3_2_9.entry_3_2_9`; statement: none (`RNotes/PartI/Chapter03/Statements.lean` holds only source locators).
Difference: platform `ch03RRReal q = Real.rpow q (1/5) * (ch03RRF q).re` versus rnote real `RNotes.PartI.Chapter02.R q` (`limUnder` of `rrApprox q`). Link: `RNotes.PartI.Chapter03.RRConvergentBridge.rrApprox_ofReal`, `RRConvergentBridge.rrApprox_tendsto_real_H_div_G`, or `RNotes.PartI.Chapter03.RRThetaBridge.R_eq_rrUnit` with `RRThetaBridge.F_eq_rrUnitC`. Here at `exp(-2α)` and `exp(-2β)`.
Difference: the node names `a`, `b`, `g` by `let`; rnote writes them inline. Hypotheses are identical.
Difference: extra conjuncts `ch03RRConverges` at `exp(-2α)` and `exp(-2β)`.
Note: the rnote module `RNotes.PartI.Chapter03.Entry_3_2_9` (or a module it imports) does not compile at the pinned toolchain, so it is not imported here; the stub compiles on its own. Import it once it builds.
-/
namespace RamanujanLostNotebook.PartI

open Filter
open scoped Topology
open RNotes.PartI.Chapter03 (G H)
open RNotes.PartI.Chapter03.RRConvergentBridge
open RNotesQseries.PartII.Ch07

-- After n+1 partial numerators, the denominator pair has lengths
-- n+1,n+2 at start 0, and the numerator pair has lengths n,n+1 at start 1.
private lemma p2m329_continuants (q : ℂ) (n : ℕ) :
    ch03Continuants (fun k : ℕ => q ^ k) (n+1) =
      ((K q 0 (n+1), K q 0 (n+2)), (K q 1 n, K q 1 (n+1))) := by
  induction n with
  | zero =>
    norm_num [ch03Continuants, K]
  | succ n ih =>
    rw [ch03Continuants, ih] <;>
      simp only [K_step q 0 (n+1), K_step q 1 n, Nat.zero_add,
        show 1+n+1=n+1+1 by omega]

private lemma p2m329_convergent (q : ℂ) (n : ℕ) :
    ch03Convergent (fun k : ℕ => q ^ k) n =
      K q 1 n / K q 0 (n+1) := by
  cases n with
  | zero => simp [ch03Convergent, ch03Continuants]
  | succ n => rw [ch03Convergent, p2m329_continuants]

private lemma p2m329_tendsto (q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (ch03Convergent (fun k : ℕ => q ^ k)) atTop
      (𝓝 (H q / G q)) := by
  have heq : ch03Convergent (fun k : ℕ => q ^ k) =
      (fun n : ℕ => rrPolyH q n / rrPoly q (n+1)) := by
    funext n
    rw [p2m329_convergent, K_eq_rrPolyH, K_eq_rrPoly]
  rw [heq]
  exact schur_quotient_tendsto q hq

private lemma p2m329_rrf (q : ℂ) (hq : ‖q‖ < 1) :
    ch03RRF q = H q / G q := by
  have ht := p2m329_tendsto q hq
  have he : ∃ z : ℂ,
      Tendsto (ch03Convergent (fun k : ℕ => q ^ k)) atTop (𝓝 z) :=
    ⟨H q / G q, ht⟩
  unfold ch03RRF ch03SequenceValue
  rw [dif_pos he]
  exact tendsto_nhds_unique (Classical.choose_spec he) ht

private lemma p2m329_real_bridge (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    ch03RRConverges (q : ℂ) ∧
      ch03RRReal q = RNotes.PartI.Chapter02.R q := by
  have hqc : ‖(q : ℂ)‖ < 1 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq0] using hq1
  have hf := p2m329_rrf (q : ℂ) hqc
  constructor
  · unfold ch03RRConverges
    rw [hf]
    exact p2m329_tendsto (q : ℂ) hqc
  · rw [ch03RRReal, hf]
    exact (RNotes.PartI.Chapter02.R_eq_of_tendsto
      (rrApprox_tendsto_real_H_div_G q hq0 hq1)).symm

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open Filter
open scoped Topology
open RNotes.PartI.Chapter03 (G H)
open RNotes.PartI.Chapter03.RRConvergentBridge
open RNotesQseries.PartII.Ch07
theorem solution (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) (h : α * β = Real.pi ^ 2 / 5) :
  let a : ℝ := ch03RRReal (Real.exp (-2 * α)) ^ 5
  let b : ℝ := ch03RRReal (Real.exp (-2 * β)) ^ 5
  let g : ℝ := ((Real.sqrt 5 + 1) / 2) ^ 5
  (ch03RRConverges ((Real.exp ((-2) * α)) : ℂ)) ∧
  (ch03RRConverges ((Real.exp ((-2) * β)) : ℂ)) ∧
  ((g + a) * (g + b) = 5 * Real.sqrt 5 * g) := by
  dsimp only
  have ha0 : 0 < Real.exp (-2 * α) := Real.exp_pos _
  have hb0 : 0 < Real.exp (-2 * β) := Real.exp_pos _
  have ha1 : Real.exp (-2 * α) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by linarith only [hα])
  have hb1 : Real.exp (-2 * β) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by linarith only [hβ])
  obtain ⟨hca, hra⟩ := p2m329_real_bridge _ ha0 ha1
  obtain ⟨hcb, hrb⟩ := p2m329_real_bridge _ hb0 hb1
  refine ⟨hca, hcb, ?_⟩
  rw [hra, hrb]
  exact RNotes.PartI.Chapter03.Entry_3_2_9.entry_3_2_9 α β hα hβ h
