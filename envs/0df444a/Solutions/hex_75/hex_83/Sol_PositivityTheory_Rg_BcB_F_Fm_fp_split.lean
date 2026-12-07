-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.Fm.fp_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T16:15:55.924821+00:00
-- url     : https://prove2.me/submissions/6c4fceba-4a05-4dbb-a651-fc544786e4f8

import Definitions.hex_13.hex_96.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelRep
import Definitions.hex_47.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyMemKGL
import Definitions.hex_76.hex_98.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelicHeckeBlocks_DoubleSumFinprodFactor
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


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
open PositivityTheory.Rg.BcB.F.Fm
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ}
namespace PositivityTheory.Rg.BcB.F.Fm
theorem _root_.solution {ι : Type} (S : Set ι) (P : Finset ι) (hPS : (↑P : Set ι) ⊆ S) (F c : ι → ℂ)
    (hF : ∀ i ∉ P, F i = c i) (hc : (S ∩ Function.mulSupport c).Finite) :
    ∏ᶠ i ∈ S, F i = (∏ i : P, F i) * ∏ᶠ i ∈ S \ ↑P, c i := by
  conv_lhs => rw [← Set.union_diff_cancel hPS]
  rw [finprod_mem_union' Set.disjoint_sdiff_right (P.finite_toSet.inter_of_left _), finprod_mem_coe_finset,
    Finset.prod_coe_sort]
  · congr 1
    exact finprod_mem_congr rfl fun i hi => hF i hi.2
  · refine hc.subset fun i hi => ⟨hi.1.1, ?_⟩
    have := hi.2; rwa [Function.mem_mulSupport, hF i hi.1.2] at this
end PositivityTheory.Rg.BcB.F.Fm
