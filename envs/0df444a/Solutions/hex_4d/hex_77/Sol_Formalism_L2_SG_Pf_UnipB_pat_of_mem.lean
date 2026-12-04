-- Prove2me | solution 1 for Formalism.L2.SG.Pf.UnipB.pat_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T14:35:34.458964+00:00
-- url     : https://prove2.me/submissions/32d90991-9295-434b-a68e-629584e88185

import Mathlib
import Definitions.hex_05.hex_65.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_UnipBasis
import Definitions.hex_8d.hex_6d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_UnipReal
import Theorems.hex_dd.hex_d2.Thm_Formalism_L2_SG_Pf_UnipB_half_of_inN
import Theorems.hex_e8.hex_c3.Thm_Formalism_L2_SG_Pf_UnipB_JBv_graded
import Theorems.hex_13.hex_de.Thm_Formalism_L2_SG_Pf_UnipB_Mv_inv
import Theorems.hex_00.hex_3f.Thm_Formalism_L2_SG_Pf_UnipB_half_to_full
import Theorems.hex_47.hex_59.Thm_P2M_Formalism_L2_SG_Pf_UnipB_JBv__graded_7d8451dad6d3
import Theorems.hex_f6.hex_6b.Thm_P2M_Formalism_L2_SG_Pf_UnipB_JBv__mul_2d583111494c


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.UnipB
open Formalism.L2.SG Formalism.L2.SG.PoincareInHH Formalism.L2.SG.Pf.Unip
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word) (v : InfinitePlace X.B.I.F)
namespace Formalism.L2.SG.Pf.UnipB
theorem _root_.solution {s : X.B.I.Ginf} (hs : s ∈ X.NinfU u) : InPat (lvk X) 1 (Mv X v s - 1) := by
  have hs' : s⁻¹ ∈ X.NinfU u := (NinfSub X.eR (X.zR u)).inv_mem hs
  have hMN : Mv X v s = sharp (JBv X v) (JBv' X v) (Mv X v s⁻¹) := by
    have := Mv_inv X v s⁻¹
    rwa [inv_inv] at this
  exact half_to_full (JBv_graded X v) (JBv'_graded X v) (JBv'_mul X v) (h₀ := D.R.rS + 1) (by omega) hMN
    (half_of_inN X u v (hs' v)) (half_of_inN X u v (hs v))
end Formalism.L2.SG.Pf.UnipB
