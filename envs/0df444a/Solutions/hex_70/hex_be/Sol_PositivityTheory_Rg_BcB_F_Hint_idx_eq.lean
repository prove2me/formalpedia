-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.Hint.idx_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:52:16.698086+00:00
-- url     : https://prove2.me/submissions/189595a5-69b4-41c0-8792-ac839d7e5ae3

import Definitions.hex_13.hex_96.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelRep
import Definitions.hex_75.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinsumOutOfLe
import Definitions.hex_fa.hex_d3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelicHeckeBlocks_RStabApply
import Theorems.hex_6c.hex_da.Thm_PositivityTheory_Rg_BcB_F_Hint_mem_rStab
import Theorems.hex_6a.hex_21.Thm_PositivityTheory_Rg_BcB_F_Hint_ind_mul
import Theorems.hex_dd.hex_3a.Thm_PositivityTheory_Rg_BcB_F_Hint_hint_ind
import Theorems.hex_a0.hex_c7.Thm_GlobalTheory_CompanionTheory_HintLevel_hint_eq_level
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.BCT PositivityTheory.Rg.BcB.E PositivityTheory.RgBcC PositivityTheory.Rg.BcB.CG PositivityTheory.Rg.BcB.G8
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.Rg.BcB.SpectralAccumulation (Hf)
open PositivityTheory.Rg.BcN.F2 (mconv)
open scoped Classical
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F
attribute [local instance] borelG borelF borelH
open PositivityTheory.Rg.BcB.F.Hint
namespace PositivityTheory.Rg.BcB.F.Hint
theorem _root_.solution {H : Type} [Group H] (K L : Subgroup H) (hLK : L ≤ K) (hidx : L.relIndex K ≠ 0) :
    ∑ᶠ q : H ⧸ L, (K : Set H).indicator (1 : H → ℂ) q.out = ((L.relIndex K : ℕ) : ℂ) := by
  have h := GlobalTheory.CompanionTheory.HintLevel.hint_eq_level H K L _ hLK (fun k hk => mem_rStab (ind_mul K (hLK hk))) hidx
  rw [hint_ind] at h
  have hc : ((L.relIndex K : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hidx
  rw [eq_inv_mul_iff_mul_eq₀ hc, mul_one] at h
  exact h.symm
end PositivityTheory.Rg.BcB.F.Hint
