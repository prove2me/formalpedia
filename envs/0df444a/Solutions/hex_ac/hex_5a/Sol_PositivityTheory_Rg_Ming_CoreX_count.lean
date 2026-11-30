-- Prove2me | solution 1 for PositivityTheory.Rg.Ming.CoreX.count
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T15:32:23.290381+00:00
-- url     : https://prove2.me/submissions/64d7d380-f1cc-4c3f-817b-2d9dc4a424c8

import Definitions.hex_32.hex_e4.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_GermIntegrals_StepSt
import Definitions.hex_e9.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HermitianFormNormSqLeReMulReStatement
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_32.hex_f1.Def_Development_WeilBound_RepresentationTheoryGL_PointAveraging_MinkowskiBalls_ValLeOneOfLc
import Theorems.hex_62.hex_d5.Thm_PositivityTheory_Rg_Ming_CoreX_entry1
import Theorems.hex_67.hex_82.Thm_PositivityTheory_Rg_Ming_CoreX_entry2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory PositivityTheory.Tls2.Ming3 GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThetaGL ValuativeRel
noncomputable section
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Ming PositivityTheory.Rg.Ming.CoreX
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.Rg.Ming.CoreX
theorem _root_.solution [Fintype 𝓀[k]] [DecidableEq 𝓀[k]] {j r : ℕ} {c ϖ : kˣ} (hϖ : valuation k (ϖ : k) < 1)
    (hU : ∀ y : 𝒪[k], valuation k (y : k) ≤ valuation k (ϖ : k) ↔ IsLocalRing.residue 𝒪[k] y = 0)
    (L : 𝓀[k] → 𝒪[k]) (hL : ∀ z, IsLocalRing.residue 𝒪[k] (L z) = z) (T : Fin j → Fin r → k) :
    (∑ ρ : Fin j → {l : Fin r // j ≤ l.val} → 𝓀[k],
      if (∀ a (l : {l : Fin r // j ≤ l.val}),
        valuation k ((c : k) * L (ρ a l) + T a l) ≤ valuation k (c : k) * valuation k (ϖ : k)) then (1 : ℂ)
      else 0) =
    if (∀ a (l : Fin r), j ≤ l.val → valuation k (T a l) ≤ valuation k (c : k)) then 1 else 0 := by
  classical
  by_cases hT : ∀ a (l : Fin r), j ≤ l.val → valuation k (T a l) ≤ valuation k (c : k)
  · rw [if_pos hT]
    have hc0 : valuation k (c : k) ≠ 0 := by simp
    let τ : Fin j → {l : Fin r // j ≤ l.val} → 𝒪[k] := fun a l => ⟨T a l / c, by
      rw [Valuation.mem_integer_iff, map_div₀, div_le_iff₀ (zero_lt_iff.2 hc0), one_mul]
      exact hT a l l.2⟩
    have hTe : ∀ a (l : {l : Fin r // j ≤ l.val}), T a l = (c : k) * τ a l := by
      intro a l
      show T a l = (c : k) * (T a l / c)
      rw [mul_div_cancel₀ _ (Units.ne_zero c)]
    have key : ∀ ρ : Fin j → {l : Fin r // j ≤ l.val} → 𝓀[k],
        (∀ a (l : {l : Fin r // j ≤ l.val}),
          valuation k ((c : k) * L (ρ a l) + T a l) ≤ valuation k (c : k) * valuation k (ϖ : k)) ↔
        ρ = fun a l => -IsLocalRing.residue 𝒪[k] (τ a l) := by
      intro ρ
      constructor
      · intro h
        funext a l
        exact (entry2 hU (L (ρ a l)) (τ a l) (ρ a l) (hL _)).1 (by rw [← hTe]; exact h a l)
      · rintro rfl a l
        rw [hTe]
        exact (entry2 hU _ _ _ (hL _)).2 rfl
    rw [Finset.sum_congr rfl (fun ρ _ => if_congr (key ρ) rfl rfl)]
    simp
  · rw [if_neg hT]
    apply Finset.sum_eq_zero
    intro ρ _
    rw [if_neg]
    intro h
    apply hT
    intro a l hl
    exact entry1 hϖ (T a l) (L (ρ a ⟨l, hl⟩)) (h a ⟨l, hl⟩)
end PositivityTheory.Rg.Ming.CoreX
