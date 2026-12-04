-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Cnt.R1.exists_W_vec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T22:47:32.937533+00:00
-- url     : https://prove2.me/submissions/3629b801-040a-46ae-b8ae-603437013de2

import Definitions.hex_83.hex_d0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_SemidefG
import Definitions.hex_fe.hex_20.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_ExistsVecOfHermRep
import Definitions.hex_24.hex_62.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_MassLand
import Definitions.hex_b1.hex_3e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_ExistsDualGen
import Theorems.hex_97.hex_52.Thm_Formalism_L2_SG_Pf_Cnt_R1_mem_Wsp
import Theorems.hex_e9.hex_77.Thm_Formalism_L2_SG_Pf_Cnt_R1_posW
import Theorems.hex_19.hex_f7.Thm_Formalism_L2_SG_Pf_Cnt_R1_two_le_Wsp
import Theorems.hex_9d.hex_cf.Thm_Formalism_HermitianLattices_Ext_L3_U0_Dv_eq
import Theorems.hex_78.hex_8c.Thm_Formalism_HermitianLattices_Ext_L3_exists_vec_of_hermRep
import Theorems.hex_ac.hex_86.Thm_Formalism_HermitianLattices_Ext_L3_hermRepUnram


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module Formalism.MainNotions.S
open Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Cnt Formalism.L2.SG.Pf.Cnt.R1
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : Formalism.BasicNotions.D7)
variable [Fact Formalism.HermitianLattices.Ext.L3.HermRepUnram]
namespace Formalism.L2.SG.Pf.Cnt.R1
theorem _root_.solution {N : ℕ} (hN : 0 < N) {e y : Fin D.R.rS → (VS D).V} {z : (VS D).V} (h : Dual e y z N)
    (t : D.host.E) (ht : star t = t) (htp : Formalism.HermitianLattices.Ext.L3.TotPos t) :
    ∃ w : (VS D).V, IsW e y z w ∧ (VS D).hT w w = t := by
  let hW : Wsp e y z →ₗ⋆[D.host.E] Wsp e y z →ₗ[D.host.E] D.host.E :=
    ((VS D).hT.comp (Wsp e y z).subtype).compl₂ (Wsp e y z).subtype
  have hs : hW.IsSymm := ⟨fun x x' => (VS D).herm.eq x x'⟩
  have hd : Formalism.HermitianLattices.Ext.L3.IsTotPosDef hW := by
    intro x hx φ
    have hx' : (x : (VS D).V) ≠ 0 := fun h0 => hx (Subtype.ext h0)
    exact posW D hN h x (mem_Wsp.1 x.2) hx' φ
  obtain ⟨x, hx⟩ := Formalism.HermitianLattices.Ext.L3.exists_vec_of_hermRep Formalism.HermitianLattices.Ext.L3.hermRepUnram D.sp.cm.cmUnram hs hd
    (two_le_Wsp D e y z) t ht htp
  exact ⟨x, mem_Wsp.1 x.2, hx⟩
end Formalism.L2.SG.Pf.Cnt.R1
