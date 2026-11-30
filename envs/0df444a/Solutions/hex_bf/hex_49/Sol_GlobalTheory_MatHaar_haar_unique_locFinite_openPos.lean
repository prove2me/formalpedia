-- Prove2me | solution 1 for GlobalTheory.MatHaar.haar_unique_locFinite_openPos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T03:03:12.880526+00:00
-- url     : https://prove2.me/submissions/13fda450-6a29-451f-a59a-cf98cf589e6e

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_9f.hex_ed.Def_Formalism_PeriodIntegrals_QuotSetU
import Definitions.hex_62.hex_3f.Def_Formalism_PeriodIntegrals_QuotInv
import Definitions.hex_f1.hex_29.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MatGroupHaarUniqueFiniteCompactOpenPos
import Theorems.hex_dd.hex_13.Thm_GlobalTheory_MatHaar_inc_cont
import Theorems.hex_e4.hex_2f.Thm_GlobalTheory_MatHaar_inc_memb
import Theorems.hex_03.hex_00.Thm_GlobalTheory_MatHaar_eq_smul_haar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.MatHaar
open PI Topology
variable {m : ℕ}
variable {G : Set (Mx m)} {hG : IsMatGroup G}
namespace GlobalTheory.MatHaar
theorem _root_.solution :
    ∀ (m : ℕ) (G : Set (Matrix (Fin m) (Fin m) ℂ)) (μ : Measure (PI.MtM m)), PI.IsMatGroup G → PI.IsHaarOnM G μ →
      (∀ μ' : Measure (PI.MtM m), PI.IsHaarOnM G μ' → ∃ c : ℝ≥0∞, 0 < c ∧ c < ⊤ ∧ μ' = c • μ) ∧
      (∀ K : Set (PI.MtM m), IsCompact K → (∀ x ∈ K, Matrix.of x ∈ G) → μ K < ⊤) ∧
      ∀ U : Set (PI.MtM m), IsOpen U → (∃ x ∈ U, Matrix.of x ∈ G) → 0 < μ U := by
  intro m G μ hG hμ
  obtain ⟨c, hc0, hct, hc⟩ := eq_smul_haar hG μ hμ
  refine ⟨fun μ' hμ' => ?_, fun K hK _ => ?_, fun U hU hx => ?_⟩
  · obtain ⟨d, hd0, hdt, hd⟩ := eq_smul_haar hG μ' hμ'
    refine ⟨d / c, ENNReal.div_pos hd0.ne' hct.ne, ENNReal.div_lt_top hdt.ne hc0.ne', ?_⟩
    rw [hd, hc, smul_smul, ENNReal.div_mul_cancel hc0.ne' hct.ne]
  · rw [hc, Measure.smul_apply, smul_eq_mul, inc_memb.map_apply]
    exact ENNReal.mul_lt_top hct (inc_closedEmb.isCompact_preimage hK).measure_lt_top
  · obtain ⟨x, hxU, hxG⟩ := hx
    rw [hc, Measure.smul_apply, smul_eq_mul, inc_memb.map_apply]
    exact ENNReal.mul_pos hc0.ne' ((hU.preimage inc_cont).measure_ne_zero _ ⟨⟨x, hxG⟩, hxU⟩)
end GlobalTheory.MatHaar
