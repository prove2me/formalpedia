-- Prove2me | solution 1 for PositivityTheory.RgUd.TP.Desc.Restr.PphiD.Lmap_bij
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:36:05.102255+00:00
-- url     : https://prove2.me/submissions/4f047a99-e9db-4356-b07f-5d93634b28aa

import Definitions.hex_ab.hex_11.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_RestrictedCharpolys_PowCardEqZero
import Definitions.hex_3a.hex_2a.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_RestrictedCharpolys_FinrankImg
import Theorems.hex_3e.hex_65.Thm_PositivityTheory_RgUd_TP_Desc_Restr_PphiD_coefF_cF
import Theorems.hex_74.hex_2d.Thm_PositivityTheory_RgUd_TP_Desc_Restr_PphiD_coefF_inj
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_7c.hex_01.Thm_P2M_PositivityTheory_RgUd_TP_Desc_Restr_PphiB___inj_9f0d281c4c68


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Desc PositivityTheory.RgUd.TP.Desc.Restr PositivityTheory.RgUd.TP.Desc.Restr.PphiD
open PositivityTheory.RgUd.T PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Desc PositivityTheory.RgUd.TP.Desc.Restr PositivityTheory.RgUd.TP.Desc.Restr.PphiA
  PositivityTheory.RgUd.TP.Desc.Restr.PphiB PositivityTheory.RgUd.TP.Desc.Restr.PphiC
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {p c d : ℕ} [Fact p.Prime] [CharP k p] (B : FB k (p ^ c) d) {n : ℕ}
omit [ValuativeRel k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.RgUd.TP.Desc.Restr.PphiD
theorem _root_.solution (S : Submodule k (Matrix (Fin n) (Fin n) k)) : Function.Bijective (Lmap B S) := by
  constructor
  · intro w w' h
    have h1 := φ_inj B (congrArg Subtype.val h)
    exact coefF_inj B ((Module.finBasis k S).equivFun.symm.injective (Subtype.ext h1))
  · rintro ⟨_, ⟨s, hs, rfl⟩⟩
    refine ⟨fun lj => B.cF ((Module.finBasis k S).equivFun ⟨s, hs⟩ lj.1) lj.2, Subtype.ext ?_⟩
    have e1 : (Module.finBasis k S).equivFun.symm (coefF B fun lj => B.cF ((Module.finBasis k S).equivFun ⟨s, hs⟩ lj.1) lj.2)
        = ⟨s, hs⟩ := by
      rw [coefF_cF, LinearEquiv.symm_apply_apply]
    exact congrArg (fun t : S => φ B (t : Matrix (Fin n) (Fin n) k)) e1
end PositivityTheory.RgUd.TP.Desc.Restr.PphiD
