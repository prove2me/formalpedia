-- Prove2me | solution 2 for GlobalTheory.TopInv.prod_det_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:41:25.358936+00:00
-- url     : https://prove2.me/submissions/fcca0a33-9313-4b1c-9cf1-0226292ce235

import Mathlib
import Definitions.hex_69.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_WeightedChainData
import Definitions.hex_75.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DatumPeriodicMulLatticeFinal
import Theorems.hex_67.hex_07.Thm_GlobalTheory_TopInv_unitV_det_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions
noncomputable section
open GlobalTheory GlobalTheory.TopInv
open Formalism.L2.Col.LocE Formalism.L2.Col.Loc
variable {E K : Type} [Field E] [NumberField E] [Field K]
variable {P : HeightOneSpectrum (𝓞 E)}
variable {q : ℕ}
namespace GlobalTheory.TopInv
theorem _root_.solution (hq : (q : 𝓞 E) ∈ P.asIdeal) (hq0 : (q : E) ≠ 0) (χ : ℕ → (𝓞 E ⧸ P.asIdeal)ˣ →* Kˣ) (r t j : ℕ)
    (M Z : ℕ → ℕ → E) (hZ : ∀ p p', IntAt P (Z p p' / q)) (hM : ∀ p p', p' < r + j * t → IntAt P (M p p')) :
    ∏ i ∈ Finset.range j, unitV (χ i) (Matrix.det (Matrix.of fun s s' : Fin t =>
        M (r + i * t + s.1) (r + i * t + s'.1) + Z (r + i * t + s.1) (r + i * t + s'.1))) =
      ∏ i ∈ Finset.range j, unitV (χ i) (Matrix.det (Matrix.of fun s s' : Fin t =>
        M (r + i * t + s.1) (r + i * t + s'.1))) := by
  refine Finset.prod_congr rfl fun i hi => ?_
  refine unitV_det_add hq hq0 (χ i) M Z hZ (fun s => r + i * t + s.1) fun s s' => hM _ _ ?_
  have h1 : (i + 1) * t ≤ j * t := Nat.mul_le_mul_right t (Finset.mem_range.1 hi)
  have := s'.2
  rw [add_mul, one_mul] at h1
  omega
end GlobalTheory.TopInv
