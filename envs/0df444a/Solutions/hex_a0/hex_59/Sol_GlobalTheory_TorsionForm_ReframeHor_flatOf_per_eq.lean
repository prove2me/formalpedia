-- Prove2me | solution 1 for GlobalTheory.TorsionForm.ReframeHor.flatOf_per_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:23:43.702975+00:00
-- url     : https://prove2.me/submissions/3fff41d9-6c39-431e-ac84-2cca44efac37

import Mathlib
import Definitions.hex_d0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameAtApply
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_68.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodVectorMoebiusTransform
import Definitions.hex_04.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapSymplecticTransform
import Definitions.hex_cb.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FderivReframeHorizontal
import Theorems.hex_1f.hex_23.Thm_GlobalTheory_TorsionForm_ReframeHor_re_vecMul_ofReal
import Theorems.hex_4f.hex_47.Thm_GlobalTheory_TorsionForm_ReframeHor_im_vecMul_ofReal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge
open scoped ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.ReframeHor
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}
namespace GlobalTheory.TorsionForm.ReframeHor
theorem _root_.solution {T : Matrix (Fin g) (Fin g) ℂ} (h : IsUnit (T.map Complex.im).det)
    (x : Fl g) : flatOf T (per T x) = x := by
  have him : (fun i => (per T x i).im) = (fun i => x (Sum.inl i)) ᵥ* T.map Complex.im := by
    ext i; simp [per, im_vecMul_ofReal]
  have hre : (fun i => (per T x i).re) =
      (fun i => x (Sum.inl i)) ᵥ* T.map Complex.re + fun i => x (Sum.inr i) := by
    ext i; simp [per, re_vecMul_ofReal]
  have hp : ((fun i => x (Sum.inl i)) ᵥ* T.map Complex.im) ᵥ* (T.map Complex.im)⁻¹ =
      fun i => x (Sum.inl i) := by
    rw [vecMul_vecMul, mul_nonsing_inv _ h, vecMul_one]
  ext (j | j) <;> simp only [flatOf, Sum.elim_inl, Sum.elim_inr, him, hre, hp] <;> simp
end GlobalTheory.TorsionForm.ReframeHor
