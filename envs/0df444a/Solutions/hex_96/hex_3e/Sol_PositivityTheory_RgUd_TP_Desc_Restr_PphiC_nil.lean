-- Prove2me | solution 1 for PositivityTheory.RgUd.TP.Desc.Restr.PphiC.nil
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T20:45:53.972377+00:00
-- url     : https://prove2.me/submissions/b29de688-8376-40d6-81b0-3c3d1c43ba7e

import Definitions.hex_4a.hex_9e.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_RestrictedCharpolys_ContinuousEF
import Definitions.hex_ab.hex_11.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_RestrictedCharpolys_PowCardEqZero
import Theorems.hex_35.hex_7a.Thm_PositivityTheory_RgUd_TP_Desc_Restr_PphiC_cen
import Theorems.hex_27.hex_b7.Thm_PositivityTheory_RgUd_TP_Desc_Restr_PphiC_pow_card_eq_zero
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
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
open Matrix Polynomial
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Desc PositivityTheory.RgUd.TP.Desc.Restr PositivityTheory.RgUd.TP.Desc.Restr.PphiC
open PositivityTheory.RgUd.T PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Desc PositivityTheory.RgUd.TP.Desc.Restr PositivityTheory.RgUd.TP.Desc.Restr.PphiA
  PositivityTheory.RgUd.TP.Desc.Restr.PphiB
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {p c d : ℕ} [Fact p.Prime] [CharP k p] (B : FB k (p ^ c) d) {n : ℕ}
omit [ValuativeRel k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.RgUd.TP.Desc.Restr.PphiC
theorem _root_.solution (Z : Subalgebra k (Matrix (Fin n) (Fin n) k)) (hn : n ≤ p ^ c) : NilBound (Z' B Z) (p ^ c) := by
  intro y hy hnil
  rw [cen] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  have hxn : IsNilpotent x := by
    obtain ⟨m, hm⟩ := hnil
    exact ⟨m, φ_inj B (by rw [map_pow, hm, map_zero])⟩
  rw [← map_pow, pow_eq_zero_of_le hn (pow_card_eq_zero x hxn), map_zero]
end PositivityTheory.RgUd.TP.Desc.Restr.PphiC
