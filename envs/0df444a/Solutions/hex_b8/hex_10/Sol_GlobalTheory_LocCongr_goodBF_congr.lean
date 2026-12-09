-- Prove2me | solution 1 for GlobalTheory.LocCongr.goodBF_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-09T00:04:04.636973+00:00
-- url     : https://prove2.me/submissions/2c2971f6-7cce-4027-87b3-f714f4349b34

import Mathlib
import Definitions.hex_55.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SmallPair
import Definitions.hex_f2.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemHomLatticeCompletionIffSupportedMaps
import Definitions.hex_a6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_GoodPositionSplitLinesReadCompletionsAtPlace
import Theorems.hex_5c.hex_6d.Thm_GlobalTheory_LocCongr_latO_congr
import Theorems.hex_8f.hex_40.Thm_GlobalTheory_LocCongr_monoAt_congr
import Theorems.hex_b7.hex_66.Thm_GlobalTheory_LocCongr_primAt_congr
import Theorems.hex_8a.hex_3b.Thm_GlobalTheory_LocCongr_colsAt_congr
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel IsLocalRing GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil GlobalTheory.SeeSaw GlobalTheory.FinPl
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.LocCongr
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ}
namespace GlobalTheory.LocCongr
theorem _root_.solution {ρ : ℕ} {B : BesLev D ρ} {J : JacLev D ρ} {LV LV' : Lat B.V} {LV₀ LV₀' : Lat B.V₀} {LW LW' : Lat J.W}
    {LW₀ : Lat J.W₀} {v : Pl D} (sV : IsSelfDualC B.V LV') (sV₀ : IsSelfDualC B.V₀ LV₀') (sW : IsSelfDualC J.W LW')
    (eV : latV B.V LV (· = v) = latV B.V LV' (· = v)) (eV₀ : latV B.V₀ LV₀ (· = v) = latV B.V₀ LV₀' (· = v))
    (eW : latV J.W LW (· = v) = latV J.W LW' (· = v)) (H : GoodBF ψ B J LV LV₀ LW LW₀ v) :
    GoodBF ψ B J LV' LV₀' LW' LW₀ v where
  tame := H.tame
  sdV := sV
  sdV₀ := sV₀
  sdW := sW
  sdW₀ := H.sdW₀
  monoV := monoAt_congr eV eV₀ H.monoV
  monoW := monoAt_congr eW rfl H.monoW
  prim := primAt_congr eV H.prim
  cols := colsAt_congr eV eW H.cols
  last := by
    rw [← latO_congr H.sdV₀ sV₀ H.sdW sW eV₀ eW]
    exact H.last
end GlobalTheory.LocCongr
