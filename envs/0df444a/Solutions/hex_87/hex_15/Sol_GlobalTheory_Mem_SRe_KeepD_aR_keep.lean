-- Prove2me | solution 1 for GlobalTheory.Mem.SRe.KeepD.aR_keep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T12:15:29.652321+00:00
-- url     : https://prove2.me/submissions/f25ae009-bf0c-4b46-83b1-cce2f9371c6f

import Mathlib
import Definitions.hex_14.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ECure
import Definitions.hex_17.hex_f6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RowDict
import Definitions.hex_e3.hex_c0.Def_Formalism_LocalToGlobal_IndefiniteReal_HeckeNonvanishing_Imports
import Definitions.hex_7b.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KeepPuVolAR
import Theorems.hex_b1.hex_6c.Thm_GlobalTheory_Mem_SRe_KeepD_aT_keep

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical
open MeasureTheory NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PackageTie2 Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ColDict Formalism.L2.SG.RowDict Formalism.L2.Forms Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.ConcreteSettingExists GlobalTheory.Mem GlobalTheory.Mem.SRe
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.SRe GlobalTheory.Mem.SRe.KeepD
variable {D : D7} (Z : New D) {X : HidaSetting D} (Y : Full X)
set_option maxHeartbeats 4000000
namespace GlobalTheory.Mem.SRe.KeepD
theorem _root_.solution {h : FinX Y} {h' : FinX (reY Z Y)} (u u' : D.what₂.Word) (t : RT Y u u') (x : ColT (h.shInj u')) :
    eCure Z h h' u (aR h u u' t x) = aR h' (wd Z u) (wd Z u') (eRT Z Y u u' t) (eCure Z h h' u' x) := by
  letI := h.fibFT t
  letI := h'.fibFT (eRT Z Y u u' t)
  unfold aR
  rw [ContinuousLinearMap.sum_apply, map_sum]
  have key : ∀ s : fib Y t, eCure Z h h' u (aT h u u' s.1 x) =
      aT h' (wd Z u) (wd Z u') (eFib Z Y u u' t s).1 (eCure Z h h' u' x) :=
    fun s => aT_keep Z Y u u' s.1 x
  exact (Fintype.sum_equiv (eFib Z Y u u' t) _ _ key).trans (ContinuousLinearMap.sum_apply _ _ _).symm
end GlobalTheory.Mem.SRe.KeepD
