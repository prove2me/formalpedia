-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.Hint.fin_supp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:24:20.499938+00:00
-- url     : https://prove2.me/submissions/0d7623a7-0934-4d68-8fd2-b92d3c762d72

import Definitions.hex_13.hex_96.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelRep
import Definitions.hex_75.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinsumOutOfLe
import Definitions.hex_fa.hex_d3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelicHeckeBlocks_RStabApply
import Theorems.hex_99.hex_25.Thm_PositivityTheory_Rg_BcB_F_Hint_coset_mem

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
theorem _root_.solution {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (W : Subgroup G)
    (hW : IsOpen (W : Set G)) (g : G → ℂ) (hg : HasCompactSupport g) :
    (Function.support fun q : G ⧸ W => g q.out).Finite := by
  obtain ⟨t, ht⟩ := hg.isCompact.elim_finite_subcover
    (fun q : G ⧸ W => (fun y => q.out⁻¹ * y) ⁻¹' (W : Set G))
    (fun q => hW.preimage (continuous_const_mul _))
    (fun y _ => Set.mem_iUnion.2 ⟨(y : G ⧸ W), (coset_mem W _ y).2 rfl⟩)
  refine t.finite_toSet.subset fun q hq => ?_
  obtain ⟨i, hi, hyi⟩ := Set.mem_iUnion₂.1 (ht (subset_tsupport g hq))
  have h := (coset_mem W i _).1 hyi
  rw [QuotientGroup.out_eq'] at h
  rw [h]
  exact hi
end PositivityTheory.Rg.BcB.F.Hint
