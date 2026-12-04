-- Prove2me | solution 1 for Formalism.L2.SG.PoincareInHH.Cut.GU.hermitian_f0_congruent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T13:13:48.037404+00:00
-- url     : https://prove2.me/submissions/cf541203-ed73-4b58-be9f-3561bba3a403

import Mathlib
import Definitions.hex_d6.hex_75.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHGamUnipKuDefs
import Definitions.hex_60.hex_00.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHLatOfLattice
import Definitions.hex_02.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HermitianETransportInvariant
import Definitions.hex_69.hex_1f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHGamUnipKuGlob
import Theorems.hex_15.hex_ea.Thm_Formalism_L2_SG_PoincareInHH_Cut_GU_zmod_cancel
import Theorems.hex_38.hex_7d.Thm_Formalism_L2_SG_Pf_unitaryCongruence_hA_int


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.Pf
open Matrix NumberField
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.PoincareInHH Formalism.L2.SG.PoincareInHH.Cut Formalism.L2.SG.PoincareInHH.Cut.GU
open Formalism.L2.SG.Pf.Level
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
namespace Formalism.L2.SG.PoincareInHH.Cut.GU
theorem _root_.solution {v : VA X.B.I} (hv : YP X u v) (a : Fin D.R.rS) : ZMod' X.B.I X.B.g (hA X.B.I (X.f0 a) v) := by
  obtain ⟨hvL, -, hf, -⟩ := hv
  obtain ⟨c, hc, hcm⟩ := (X.basisApprox a).2
  have h1 := Z_left X hcm hvL
  rw [hA_natsmul_left, hA_sub_left] at h1
  have h0 : hA X.B.I (incl X.B.I (crdOf X.B.I X.ιE X.bas (X.fY a))) v = 0 := hf a
  rw [h0, sub_zero] at h1
  exact zmod_cancel X (unitaryCongruence.hA_int X.B.I (X.vectorsInLattice.1 a).2 hvL) hc h1
end Formalism.L2.SG.PoincareInHH.Cut.GU
