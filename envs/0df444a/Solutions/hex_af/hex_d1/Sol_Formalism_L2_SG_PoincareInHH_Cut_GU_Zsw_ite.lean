-- Prove2me | solution 1 for Formalism.L2.SG.PoincareInHH.Cut.GU.Zsw_ite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T09:01:38.976999+00:00
-- url     : https://prove2.me/submissions/f8418d2c-4392-4c2e-b859-71aa07e16de8

import Mathlib
import Definitions.hex_d6.hex_75.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHGamUnipKuDefs
import Definitions.hex_02.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HermitianETransportInvariant
import Definitions.hex_cb.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHGamUnipKuProj
import Theorems.hex_e3.hex_78.Thm_Formalism_L2_SG_PoincareInHH_Cut_GU_Zswap
import Theorems.hex_2c.hex_9b.Thm_Formalism_L2_SG_Pf_unitaryCongruence_Z_sig
import Theorems.hex_c9.hex_7e.Thm_Formalism_L2_SG_Pf_unitaryCongruence_hA_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open Matrix
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.PoincareInHH Formalism.L2.SG.PoincareInHH.Cut Formalism.L2.SG.PoincareInHH.Cut.GU
open Formalism.L2.SG.Pf.Level
variable {D : D7} (X : HidaSetting D)
namespace Formalism.L2.SG.PoincareInHH.Cut.GU
theorem _root_.solution {m : ℕ} {u v : VA X.B.I} {c d : Fin m} (x : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F)
    (h : ZMod' X.B.I X.B.g (hA X.B.I u v - if c = d then x else 0)) :
    ZMod' X.B.I X.B.g ((if d = c then sigA X.B.I x else 0) - hA X.B.I v u) := by
  have h' := Formalism.L2.SG.Pf.unitaryCongruence.Z_sig X.B.I X.B.g h
  rw [map_sub, ← Formalism.L2.SG.Pf.unitaryCongruence.hA_symm X.B.I u v] at h'
  have h'' := Zswap X h'
  have e : sigA X.B.I (if c = d then x else 0) = if d = c then sigA X.B.I x else 0 := by
    by_cases h1 : d = c
    · subst h1; rw [if_pos rfl, if_pos rfl]
    · rw [if_neg h1, if_neg (Ne.symm h1), map_zero]
  rw [e] at h''
  exact h''
end Formalism.L2.SG.PoincareInHH.Cut.GU
