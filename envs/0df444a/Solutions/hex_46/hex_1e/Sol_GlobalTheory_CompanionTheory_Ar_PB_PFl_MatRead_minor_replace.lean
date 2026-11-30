-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.PFl.MatRead.minor_replace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:46:04.003972+00:00
-- url     : https://prove2.me/submissions/e5f0b2ff-2273-4a61-9e9e-81af62463f20

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_77.hex_32.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_UpVApply
import Definitions.hex_e5.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MinorIJLowerUniSwap
import Theorems.hex_cf.hex_a5.Thm_GlobalTheory_CompanionTheory_Ar_PB_PFl_MatRead_exists_sign
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WMan
open GlobalTheory.CompanionTheory.Ar.PB.PFl
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.PFl GlobalTheory.CompanionTheory.Ar.PB.PFl.MatRead
namespace GlobalTheory.CompanionTheory.Ar.PB.PFl.MatRead
theorem _root_.solution : ∀ (N : ℕ) (X : Matrix (Fin N) (Fin N) ℂ) (S : Finset (Fin N)) (a b : Fin N), IsLowerUni X → a ∉ S → b ∈ S → b < a → (∀ c ∈ S, c ≠ b → X c b = 0) → minorIJ X (insert a (S.erase b)) S = pSgn S a b * X a b ∧ pSgn S a b ≠ 0 := by
  intro N X S a b hX ha hb hba hcol
  obtain ⟨c, hc0, hc⟩ := exists_sign S a b ha hb
  have hab : a ≠ b := (ne_of_lt hba).symm
  have hY : IsLowerUni (1 + Matrix.single a b (1 : ℂ)) := by
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · rw [Matrix.add_apply, Matrix.one_apply_eq, Matrix.single_apply,
        if_neg (fun h1 => hab (h1.1.trans h1.2.symm)), add_zero]
    · rw [Matrix.add_apply, Matrix.one_apply_ne (ne_of_lt hij), Matrix.single_apply,
        if_neg (fun h1 => lt_asymm hba (by rw [h1.1, h1.2]; exact hij)), add_zero]
  have hYcol : ∀ d ∈ S, d ≠ b → (1 + Matrix.single a b (1 : ℂ)) d b = 0 := by
    intro d hd hdb
    have hda : d ≠ a := fun h1 => ha (h1 ▸ hd)
    rw [Matrix.add_apply, Matrix.one_apply_ne hdb, Matrix.single_apply,
      if_neg (fun h1 => hda h1.1.symm), add_zero]
  have hp : pSgn S a b = c := by
    rw [pSgn, hc _ hY hYcol, Matrix.add_apply, Matrix.one_apply_ne hab, Matrix.single_apply,
      if_pos ⟨rfl, rfl⟩, zero_add, mul_one]
  rw [hp]
  exact ⟨hc X hX hcol, hc0⟩
end GlobalTheory.CompanionTheory.Ar.PB.PFl.MatRead
