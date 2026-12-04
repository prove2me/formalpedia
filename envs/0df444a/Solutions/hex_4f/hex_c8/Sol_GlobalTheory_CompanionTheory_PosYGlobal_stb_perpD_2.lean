-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.PosYGlobal.stb_perpD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T16:24:30.132913+00:00
-- url     : https://prove2.me/submissions/40d7262f-90dd-4ec6-bad2-62cbec456cca

import Mathlib
import Definitions.hex_0a.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_NonEllFlag
import Definitions.hex_d2.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LogSizeNonneg
import Theorems.hex_2c.hex_a8.Thm_GlobalTheory_CompanionTheory_PosYGlobal_mem_perpD_iff
import Theorems.hex_41.hex_65.Thm_GlobalTheory_CompanionTheory_PosYGlobal_bform_nrm_nrm
import Theorems.hex_74.hex_ff.Thm_GlobalTheory_CompanionTheory_PosYGlobal_stb_mem
import Theorems.hex_1c.hex_3d.Thm_GlobalTheory_CompanionTheory_PosYGlobal_stb_ex

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PosYGlobal
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
namespace GlobalTheory.CompanionTheory.PosYGlobal
theorem _root_.solution {d : GL (Fin n) E} {B : Submodule E (Fin n → E)} (hB : Stb d B) :
    Stb d (perpD (conjE E) d B) := by
  apply le_antisymm
  · rintro _ ⟨v, hv, rfl⟩
    refine (mem_perpD_iff d B _).2 fun b hb => ?_
    obtain ⟨c, hc, rfl⟩ := stb_ex hB hb
    rw [Matrix.toLin'_apply, bform_nrm_nrm]
    exact (mem_perpD_iff d B v).1 hv c hc
  · intro v hv
    have hinv : (nrm d).val *ᵥ ((nrm d)⁻¹.val *ᵥ v) = v := by
      rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]
    refine ⟨(nrm d)⁻¹.val *ᵥ v, (mem_perpD_iff d B _).2 fun b hb => ?_, by rw [Matrix.toLin'_apply, hinv]⟩
    rw [← bform_nrm_nrm, hinv]
    exact (mem_perpD_iff d B v).1 hv _ (stb_mem hB hb)
end GlobalTheory.CompanionTheory.PosYGlobal
