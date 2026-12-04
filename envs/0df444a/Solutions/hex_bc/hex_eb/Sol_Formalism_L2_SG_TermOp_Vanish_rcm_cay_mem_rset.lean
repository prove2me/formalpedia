-- Prove2me | solution 1 for Formalism.L2.SG.TermOp.Vanish.rcm_cay_mem_rset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T15:38:42.533539+00:00
-- url     : https://prove2.me/submissions/656a921c-af6e-4a8c-a316-b903188fadb9

import Mathlib
import Definitions.hex_ff.hex_5b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RCocompactPf
import Definitions.hex_cf.hex_75.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RCocompactPfConj
import Definitions.hex_22.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RCocompactPfMain
import Theorems.hex_f0.hex_81.Thm_Formalism_L2_SG_TermOp_Vanish_rcm_gr_mul_inv
import Theorems.hex_bd.hex_77.Thm_Formalism_L2_SG_TermOp_Vanish_rcm_rset_iff
import Theorems.hex_46.hex_ad.Thm_Formalism_L2_SG_Pf_Unip_cay_sub_one
import Theorems.hex_9d.hex_8e.Thm_Formalism_L2_SG_Pf_Unip_conj_cay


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
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.Pf.UnipB Formalism.L2.SG.Pf.Unip
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.TermOp Formalism.L2.SG.TermOp.Vanish
open Formalism.L2.SG.Full
variable {D : D7} {X : HidaSetting D} {u u' : D.what₂.Word} {what₂ rows' : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
namespace Formalism.L2.SG.TermOp.Vanish
theorem _root_.solution (t : GTerm X u u' (X.Fu u) (X.Fu u') what₂ rows') {M : GL (Fin X.B.I.n) X.B.I.E}
    (hx : ∀ v, uMat (t.pt.1 v) = (X.B.I.P v)⁻¹ * (M : Matrix _ _ _).map (X.B.I.φ v) * X.B.I.P v)
    (Z : InfinitePlace X.B.I.F → Matrix (Kap X) (Kap X) ℂ) (hZ : ∀ v, InPat (lvk X) 1 (Z v))
    (hZc : ∀ v, InPat (lvk X) 1 ((Gr X (↑M⁻¹ : Matrix _ _ _)).map (X.B.I.φ v) * Z v *
      (Gr X (M : Matrix _ _ _)).map (X.B.I.φ v)))
    (N : ℕ) (s : X.B.I.Ginf) (hs : ∀ v, Mv X v s = Formalism.L2.SG.Pf.Unip.cay N (Z v)) : s ∈ Rset t := by
  rw [rcm_rset_iff t hx]
  intro v
  have hGG : (Gr X (M : Matrix _ _ _)).map (X.B.I.φ v) * (Gr X (↑M⁻¹ : Matrix _ _ _)).map (X.B.I.φ v) = 1 := by
    rw [← Matrix.map_mul, rcm_gr_mul_inv, Matrix.map_one _ (map_zero _) (map_one _)]
  rw [hs v, conj_cay hGG]
  exact ⟨cay_sub_one N (hZ v), cay_sub_one N (hZc v)⟩
end Formalism.L2.SG.TermOp.Vanish
