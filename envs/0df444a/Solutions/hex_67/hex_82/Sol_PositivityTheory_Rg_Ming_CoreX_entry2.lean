-- Prove2me | solution 1 for PositivityTheory.Rg.Ming.CoreX.entry2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:22:23.022777+00:00
-- url     : https://prove2.me/submissions/d9647962-02b2-4783-b1aa-06ee954b294d

import Definitions.hex_32.hex_e4.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_GermIntegrals_StepSt
import Definitions.hex_e9.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HermitianFormNormSqLeReMulReStatement
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_32.hex_f1.Def_Development_WeilBound_RepresentationTheoryGL_PointAveraging_MinkowskiBalls_ValLeOneOfLc
import Theorems.hex_0e.hex_26.Thm_PositivityTheory_Rg_Ming_CoreX_vmul_le_iff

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
theorem _root_.solution {c ϖ : kˣ}
    (hU : ∀ y : 𝒪[k], valuation k (y : k) ≤ valuation k (ϖ : k) ↔ IsLocalRing.residue 𝒪[k] y = 0)
    (y τ : 𝒪[k]) (ρ0 : 𝓀[k]) (hy : IsLocalRing.residue 𝒪[k] y = ρ0) :
    valuation k ((c : k) * y + (c : k) * τ) ≤ valuation k (c : k) * valuation k (ϖ : k) ↔
      ρ0 = -IsLocalRing.residue 𝒪[k] τ := by
  rw [← mul_add, Valuation.map_mul, vmul_le_iff (by simp),
    show (y : k) + τ = ((y + τ : 𝒪[k]) : k) from rfl, hU, map_add, hy, eq_neg_iff_add_eq_zero]
end PositivityTheory.Rg.Ming.CoreX
