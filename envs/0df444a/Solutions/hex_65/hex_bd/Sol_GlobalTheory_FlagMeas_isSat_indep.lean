-- Prove2me | solution 1 for GlobalTheory.FlagMeas.isSat_indep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T01:02:17.032478+00:00
-- url     : https://prove2.me/submissions/1b15b3f2-3305-4d31-8d84-6901a07b36ae

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_fe.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteAdelicUnitaryCongruenceTopology
import Definitions.hex_60.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointLatticeIntersectionSelfDualProperties
import Definitions.hex_1f.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetHasFlag
import Theorems.hex_00.hex_36.Thm_GlobalTheory_FlagMeas_rk_eq
import Theorems.hex_91.hex_11.Thm_GlobalTheory_FlagMeas_isLat
import Theorems.hex_81.hex_ec.Thm_Formalism_F_saturProps
import Theorems.hex_83.hex_3b.Thm_Formalism_HN_satBasic
import Theorems.hex_d5.hex_91.Thm_Formalism_HN_satBasic_zl_mono
import Theorems.hex_3d.hex_98.Thm_Formalism_HN_satR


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
open GlobalTheory GlobalTheory.FlagMeas
namespace GlobalTheory.FlagMeas
theorem _root_.solution (I : AutInst) (x y : I.GA) (A B : Submodule (𝓞 I.E) (Fin I.n → I.E)) (hA : A.FG)
    (h : IsSat (rho I x) A B) : IsSat (rho I y) A B := by
  have hBA : B ≤ A := h.1
  have hB : B.FG := Submodule.FG.of_le hA hBA
  have hLy := isLat I y A hA
  obtain ⟨N', hBN, hNA, hz⟩ := Formalism.HN.satR _ _ _ (rho I y) A B hLy hBA
  obtain ⟨hsat, -, hrk⟩ := Formalism.F.saturProps _ (zl (rho I y) A) (zl (rho I y) B) hLy.2
    (Formalism.HN.satBasic_zl_mono (rho I y) hBA)
  have hN' : N'.FG := Submodule.FG.of_le hA hNA
  have hrky : rk (rho I y) N' = rk (rho I y) B := by
    show Formalism.F.rk (zl (rho I y) N') = Formalism.F.rk (zl (rho I y) B)
    rw [hz, hrk]
  have hrkx : rk (rho I x) N' = rk (rho I x) B := by
    rw [rk_eq I y N' hN', rk_eq I y B hB] at hrky
    rw [rk_eq I x N' hN', rk_eq I x B hB, hrky]
  have hNB : N' = B := (Formalism.HN.satBasic _ _ _ (rho I x) A (isLat I x A hA)).2.2.1 B N' h hBN hNA hrkx
  rw [← hNB]
  refine ⟨hNA, ?_⟩
  rw [hz]
  exact hsat
end GlobalTheory.FlagMeas
