-- Prove2me | solution 2 for GlobalTheory.TopInv.unitV_det_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:12:03.031081+00:00
-- url     : https://prove2.me/submissions/cb3fb7b7-f8d9-4068-b017-adf3511f5dc8

import Mathlib
import Definitions.hex_69.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_WeightedChainData
import Definitions.hex_75.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DatumPeriodicMulLatticeFinal
import Theorems.hex_67.hex_ba.Thm_GlobalTheory_TopInv_redP_det_congr
import Theorems.hex_fe.hex_8a.Thm_GlobalTheory_TopInv_unitV_congr
import Theorems.hex_d6.hex_5d.Thm_GlobalTheory_TopInv_intAt_of_div
import Theorems.hex_3b.hex_1f.Thm_GlobalTheory_TopInv_redP_add_q
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add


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
theorem _root_.solution (hq : (q : 𝓞 E) ∈ P.asIdeal) (hq0 : (q : E) ≠ 0) (χ : (𝓞 E ⧸ P.asIdeal)ˣ →* Kˣ) {t : ℕ}
    (M Z : ℕ → ℕ → E) (hZ : ∀ p p', IntAt P (Z p p' / q)) (f : Fin t → ℕ) (hM : ∀ s s', IntAt P (M (f s) (f s'))) :
    unitV χ (Matrix.det (Matrix.of fun s s' : Fin t => M (f s) (f s') + Z (f s) (f s'))) =
      unitV χ (Matrix.det (Matrix.of fun s s' : Fin t => M (f s) (f s'))) :=
  unitV_congr χ (redP_det_congr _ _ (fun s s' => (hM s s').add (intAt_of_div hq0 (hZ _ _))) hM
    fun s s' => redP_add_q hq hq0 _ (hZ _ _))
end GlobalTheory.TopInv
