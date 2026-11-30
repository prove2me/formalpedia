-- Prove2me | solution 1 for GlobalTheory.PointEquivariance.step_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T03:36:09.657514+00:00
-- url     : https://prove2.me/submissions/0eb9b053-822a-4c43-9e31-cca86e45408d

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_ed.hex_b1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsSpan
import Definitions.hex_26.hex_81.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsApprox
import Definitions.hex_53.hex_7d.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsEquiv
import Definitions.hex_2d.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointRationalEquivariance
import Theorems.hex_ed.hex_df.Thm_GlobalTheory_PointEquivariance_largestSize_eq
import Theorems.hex_18.hex_60.Thm_GlobalTheory_PointEquivariance_sSup_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Count Formalism.MainNotions.S Formalism.HN Formalism.REAL Matrix NumberField MeasureTheory Finset
noncomputable section
open GlobalTheory GlobalTheory.PointEquivariance
variable (I : AutInst) (x x' : I.GA)
  (Φ : Submodule (𝓞 I.E) (Fin I.n → I.E) ≃o Submodule (𝓞 I.E) (Fin I.n → I.E))
namespace GlobalTheory.PointEquivariance
theorem _root_.solution (hl : lamX I x' = Φ (lamX I x))
    (hz : ∀ N, zl (Formalism.HermitianLatticesTheory.realize (bas I) (frm I x')) (Φ N) = zl (Formalism.HermitianLatticesTheory.realize (bas I) (frm I x)) N)
    (hr : ∀ N, rkK (Φ N) = rkK N) (t : ℝ) :
    stepLe I x' t = Φ (stepLe I x t) ∧ stepLt I x' t = Φ (stepLt I x t) := by
  have hls : ∀ N, Formalism.HN.largestSize (bas I) (frm I x') (Φ N) = Formalism.HN.largestSize (bas I) (frm I x) N :=
    largestSize_eq (bas I) (frm I x) (frm I x') Φ hz hr
  constructor
  · unfold stepLe
    rw [hl]
    exact sSup_eq Φ (lamX I x) _ _ (fun N => by rw [hls])
  · unfold stepLt
    rw [hl]
    exact sSup_eq Φ (lamX I x) _ _ (fun N => by rw [hls])
end GlobalTheory.PointEquivariance
