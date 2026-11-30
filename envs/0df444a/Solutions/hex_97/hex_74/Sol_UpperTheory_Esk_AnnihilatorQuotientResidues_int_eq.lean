-- Prove2me | solution 1 for UpperTheory.Esk.AnnihilatorQuotientResidues.int_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T00:25:28.352949+00:00
-- url     : https://prove2.me/submissions/b32ad0a8-5ffa-45a6-a61b-211fd3597cf6

import Definitions.hex_b5.hex_8d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ComplexMinusRealLineMeasureCoordinates
import Definitions.hex_e2.hex_98.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ActionIntegralSwapProof
import Theorems.hex_fe.hex_48.Thm_UpperTheory_Esk_AnnihilatorQuotientResidues_int_split
import Theorems.hex_b8.hex_c6.Thm_UpperTheory_Esk_AnnihilatorQuotientResidues_int_term

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal
open UpperTheory UpperTheory.Esk UpperTheory.Esk.AnnihilatorQuotientResidues
variable {G Y : Type} [Group G] [MeasurableSpace Y] [MulAction G Y] {μ : Measure Y}
namespace UpperTheory.Esk.AnnihilatorQuotientResidues
theorem _root_.solution [Countable G] (hP : Pres G μ) {b b' : Y → ℝ} (hb : IsCut G b) (hb' : IsCut G b')
    (u : Y → ℂ) (hu : Measurable u) (hinv : ∀ (g : G) y, u (g • y) = u y)
    (hi : Integrable (fun y => b y • u y) μ) (hi' : Integrable (fun y => b' y • u y) μ) :
    ∫ y, b y • u y ∂μ = ∫ y, b' y • u y ∂μ := by
  rw [int_split hP hb hb' u hu hi, int_split hP hb' hb u hu hi']
  calc _ = ∑' g : G, ∫ y, b (g⁻¹ • y) • (b' y • u y) ∂μ := tsum_congr (int_term hP u hinv)
    _ = _ := (Equiv.inv G).tsum_eq (fun g => ∫ y, b (g • y) • (b' y • u y) ∂μ)
end UpperTheory.Esk.AnnihilatorQuotientResidues
