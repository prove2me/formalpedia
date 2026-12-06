-- Prove2me | solution 1 for Formalism.L2.SG.LoopsTies.admissible_family_raise
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T23:44:49.035509+00:00
-- url     : https://prove2.me/submissions/7cb0f2bb-e034-41a8-8d54-25caaab26584

import Mathlib
import Definitions.hex_ba.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LoopRowSOf
import Definitions.hex_fe.hex_88.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LoopBFrame
import Definitions.hex_b8.hex_ff.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LoopBGenIdx
import Definitions.hex_fe.hex_22.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LoopRowSB
import Theorems.hex_c2.hex_6a.Thm_Formalism_L2_SG_LoopsTies_admissible_raise
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_be.hex_b5.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_raise
import Theorems.hex_60.hex_01.Thm_Formalism_L2_SG_LoopsFinal_family_admitted_of_parts
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full
  Formalism.L2.SG.RowsConc Formalism.L2.SG.PackageTie2 Formalism.L2.SG.TermTieOf Formalism.L2.SG.LoopTieOf Formalism.L2.SG.LoopsFinal Formalism.FourierDecayAlt
  Formalism.L2.SG.ThmSOwn
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LoopsTies
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (C0 : ℝ) {𝒞 : FamClass} (sel : SSel 𝒞) (yF : ∀ {eps : ℝ} (Fm : FamP eps), 𝒞 Fm → ℝ)
namespace Formalism.L2.SG.LoopsTies
theorem _root_.solution {eps : ℝ} {Fm : FamP eps} {C1 : ℝ} (y : ℝ)
    (At : ∀ x, (Fm.raise y).x1 < x → ∀ i : Fm.Ix x, TermTie (Fm.D x i))
    (Yt : ∀ x (hx : (Fm.raise y).x1 < x) (i : Fm.Ix x) (u u' : (Fm.D x i).what₂.Word),
      LoopTie (Fm.D x i) (Fm.L x i) (At x hx i) u u' C1)
    (h : AdmRec Fm C1) (hV : ∀ Cg cb Cu cT CT C0 A : ℝ, VanishingOnXAndXPlus.FamilyTermVolumeSmallCellBound (Fm.raise y) C1 At Yt Cg cb Cu cT CT C0 A) :
    VanishingOnXAndXPlus.AdmF (Fm.raise y) C1 At Yt :=
  family_admitted_of_parts (Fm.raise y) C1 At Yt (admissible_raise y h) hV
end Formalism.L2.SG.LoopsTies
