-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.Slots.F_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-08T00:04:05.802657+00:00
-- url     : https://prove2.me/submissions/176e0ad9-f63f-4e82-8e35-fae5f321c53e

import Definitions.hex_13.hex_96.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelRep
import Definitions.hex_87.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteRestrictionVanishing
import Definitions.hex_ed.hex_08.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralOfTwistConjugatePlace
import Definitions.hex_4f.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemKGLIffVal
import Definitions.hex_79.hex_6d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_TopoThetaRCont
import Definitions.hex_f7.hex_b5.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelicHeckeBlocks_PPositions
import Theorems.hex_f0.hex_a6.Thm_PositivityTheory_Rg_BcB_F_Slots_loc_thF_congr
import Theorems.hex_17.hex_d1.Thm_PositivityTheory_Rg_BcB_F_Slots_cP_cP
import Theorems.hex_be.hex_f8.Thm_PositivityTheory_Rg_BcB_F_Slots_cP_eq_of_not_split
import Theorems.hex_d5.hex_97.Thm_GlobalTheory_CompanionTheory_SuppFinTw_mem_or_conj
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_63.hex_70.Thm_GlobalTheory_CuspRep_LocSph_gl_ext
import Theorems.hex_81.hex_49.Thm_GlobalTheory_CuspRep_LocUniq_gl_ext
import Theorems.hex_06.hex_4a.Thm_GlobalTheory_EulerTwRestr_gl_ext
import Theorems.hex_94.hex_68.Thm_GlobalTheory_EulerTw_Comm_thF_thF
import Theorems.hex_70.hex_c1.Thm_GlobalTheory_UnitarySplit_gl_ext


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
open PositivityTheory.Rg.BcB.F.Slots
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace PositivityTheory.Rg.BcB.F.Slots
theorem _root_.solution {n : ℕ} {S : Set (Pl E)} (hS : IsSection S) {g h : GL (Fin n) (Af E)}
    (H : ∀ i : Slot S, cpn n i g = cpn n i h) : g = h := by
  refine GlobalTheory.EulerTwRestr.gl_ext fun u => ?_
  rcases GlobalTheory.CompanionTheory.SuppFinTw.mem_or_conj hS u with hu | ⟨v, hv, rfl⟩
  · exact H (.inl ⟨u, hu⟩)
  · by_cases hsp : IsSplitAt v
    · have H2 : loc n (cP (cP v)) (thF E n g) = loc n (cP (cP v)) (thF E n h) := by
        rw [cP_cP]
        exact H (.inr ⟨v, hv, hsp⟩)
      have := loc_thF_congr (cP v) H2
      rwa [GlobalTheory.EulerTw.Comm.thF_thF, GlobalTheory.EulerTw.Comm.thF_thF] at this
    · show loc n (cP v) g = loc n (cP v) h
      rw [cP_eq_of_not_split hsp]
      exact H (.inl ⟨v, hv⟩)
end PositivityTheory.Rg.BcB.F.Slots
