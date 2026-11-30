-- Prove2me | solution 1 for GlobalTheory.EisSep.lim_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:56:00.084467+00:00
-- url     : https://prove2.me/submissions/23f1515b-9740-4908-99a5-1f8fa737e0cd

import Mathlib
import Definitions.hex_a4.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIndexOfGammaLe
import Definitions.hex_3d.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsEisensteinSlashNeOutsideGamma
import Theorems.hex_61.hex_4d.Thm_GlobalTheory_EisSep_eq_of_zero
import Theorems.hex_47.hex_4c.Thm_GlobalTheory_EisSep_cast_zero_one
import Theorems.hex_75.hex_a2.Thm_GlobalTheory_OddFrame_IsCF_coe_toCF
import Theorems.hex_5c.hex_f7.Thm_GlobalTheory_OddFrame_IsMF_coe_toLevelOne
import Theorems.hex_29.hex_04.Thm_GlobalTheory_OddFrame_IsMF_coe_toMF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.OddFrame.IsCF.coe_toCF
attribute [local simp] GlobalTheory.OddFrame.IsMF.coe_toLevelOne
attribute [local simp] GlobalTheory.OddFrame.IsMF.coe_toMF



set_option autoImplicit false
open UpperHalfPlane Filter GlobalTheory.OddFrame
open ModularForm (E₄ E₆)
open scoped MatrixGroups ModularForm Manifold Topology
noncomputable section
open GlobalTheory GlobalTheory.EisSep
open EisensteinSeries Complex
namespace GlobalTheory.EisSep
theorem _root_.solution {M : ℕ} {c : Fin 2 → ZMod M} (hc : c ≠ ![0, 1]) : ∑' v : gammaSet M 1 c, lim0 v ≠ 1 := by
  have key : ∀ v : gammaSet M 1 c, v.1 ≠ ![0, -1] → lim0 v = 0 := by
    intro v hv
    by_contra hne
    have h0 : v.1 0 = 0 := by by_contra h; simp [lim0, h] at hne
    rcases eq_of_zero v.2 h0 with h | h
    · exact hc (by rw [← v.2.1, h, cast_zero_one])
    · exact hv h
  by_cases hm : (![0, -1] : Fin 2 → ℤ) ∈ gammaSet M 1 c
  · rw [tsum_eq_single ⟨_, hm⟩ fun v hv => key v fun h => hv (Subtype.ext h)]
    simp only [lim0]
    norm_num
  · rw [tsum_congr fun v => key v fun h => hm (h ▸ v.2)]
    simp
end GlobalTheory.EisSep
