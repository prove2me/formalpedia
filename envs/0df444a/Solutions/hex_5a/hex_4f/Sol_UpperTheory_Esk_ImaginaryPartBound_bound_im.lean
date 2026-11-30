-- Prove2me | solution 1 for UpperTheory.Esk.ImaginaryPartBound.bound_im
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T00:18:12.377802+00:00
-- url     : https://prove2.me/submissions/4c8e3696-9714-448a-ba94-dacd40982652

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_f4.hex_07.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ImaginaryPartBoundProof

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk UpperTheory.Esk.ImaginaryPartBound
open UpperTheory.Esk
variable {F I Gf : Type} [Field F] [Group Gf] [Fintype I] (D : Dat F I Gf)
namespace UpperTheory.Esk.ImaginaryPartBound
theorem _root_.solution [Nonempty I] {C c : ℝ} (hc : 0 < c) (z : X I) (hz : Sg C c z) (B : ℝ)
    (hB : ∏ v, |(z v).1.im| ≤ B) (v : I) : |(z v).1.im| ≤ C * max 1 B := by
  obtain ⟨v0, hv0⟩ := Finite.exists_min (fun u => |(z u).1.im|)
  have hC0 : 0 ≤ C := le_trans (abs_nonneg _) (hz v).1
  have h1 := (hz v).2.2 v0
  suffices hm : |(z v0).1.im| ≤ max 1 B from h1.trans (mul_le_mul_of_nonneg_left hm hC0)
  by_cases hle : |(z v0).1.im| ≤ 1
  · exact hle.trans (le_max_left _ _)
  · push Not at hle
    have hP : |(z v0).1.im| ^ (Finset.univ : Finset I).card ≤ ∏ u, |(z u).1.im| := by
      calc |(z v0).1.im| ^ (Finset.univ : Finset I).card = ∏ _u : I, |(z v0).1.im| := (Finset.prod_const _).symm
        _ ≤ ∏ u, |(z u).1.im| := Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun u _ => hv0 u)
    have hcard : (Finset.univ : Finset I).card ≠ 0 := Finset.card_ne_zero.mpr Finset.univ_nonempty
    have hself : |(z v0).1.im| ≤ |(z v0).1.im| ^ (Finset.univ : Finset I).card := by
      exact le_self_pow₀ hle.le hcard
    exact le_max_of_le_right (hself.trans (hP.trans hB))
end UpperTheory.Esk.ImaginaryPartBound
