-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.CG.ActEq.gInf_infP_inv_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:35:16.149076+00:00
-- url     : https://prove2.me/submissions/fd41af9f-20c8-4d2e-9de4-1ac79599f2ac

import Definitions.hex_67.hex_44.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_IntegrableTens
import Definitions.hex_b6.hex_b9.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PActEq
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.BcB.E PositivityTheory.RgBcC
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.Rg.BcB.SpectralAccumulation (Hf finH)
open scoped Classical
attribute [local instance] PositivityTheory.Rg.BcB.E.borelH
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.CG
open PositivityTheory.Rg.BcB.CG.ActEq
open prime_not_mem_section_base_place
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b n : ℕ}
namespace PositivityTheory.Rg.BcB.CG.ActEq
theorem _root_.solution (y : InfinitePlace E → G n) (w : InfinitePlace E) (z : GA E n) :
    gInf w ((infP n y)⁻¹ * z) = (y w)⁻¹ * gInf w z := by
  rw [map_mul, map_inv, gInf_infP]
end PositivityTheory.Rg.BcB.CG.ActEq
