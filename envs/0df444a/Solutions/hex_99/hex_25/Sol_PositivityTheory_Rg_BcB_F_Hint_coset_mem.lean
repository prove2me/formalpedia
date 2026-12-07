-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.Hint.coset_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:18:27.762856+00:00
-- url     : https://prove2.me/submissions/5c5e69a9-c64e-4d4d-8fcf-f50c0a8cda5f

import Definitions.hex_13.hex_96.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelRep
import Definitions.hex_75.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinsumOutOfLe
import Definitions.hex_fa.hex_d3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelicHeckeBlocks_RStabApply
import Theorems.hex_2a.hex_a7.Thm_Formalism_IndefR_FWT_KapIs_eq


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
theorem _root_.solution {G : Type} [Group G] (W : Subgroup G) (q : G ⧸ W) (y : G) :
    y ∈ (fun y => q.out⁻¹ * y) ⁻¹' (W : Set G) ↔ (y : G ⧸ W) = q := by
  show q.out⁻¹ * y ∈ W ↔ _
  rw [← QuotientGroup.eq, QuotientGroup.out_eq', eq_comm]
end PositivityTheory.Rg.BcB.F.Hint
