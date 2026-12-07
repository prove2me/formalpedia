-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.CG.PMul.entA_convK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:42:33.61199+00:00
-- url     : https://prove2.me/submissions/847bd587-8a63-4e54-911c-7a903fc205e1

import Definitions.hex_9f.hex_e3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_CompatFub
import Definitions.hex_f7.hex_e4.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_EntryLeOfLg
import Theorems.hex_aa.hex_7b.Thm_PositivityTheory_Rg_BcB_CG_PMul_isMult_cts
import Theorems.hex_bc.hex_0b.Thm_PositivityTheory_Rg_BcB_CG_PMul_ent_conv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.BcB.E PositivityTheory.RgBcC
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.Rg.BcB.SpectralAccumulation (Hf finH)
open scoped Classical
attribute [local instance] PositivityTheory.Rg.BcB.E.borelH
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.CG
open PositivityTheory.Rg.BcB.CG.PMul
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b n : ℕ}
namespace PositivityTheory.Rg.BcB.CG.PMul
theorem _root_.solution [MeasurableSpace (G n)] [BorelSpace (G n)] (μ : Measure (G n)) [μ.IsHaarMeasure] {μ' : Measure (G n)}
    {M : Mods E n} {k k' : Kers M} {val val' T T'} (hk : IsMults μ k val T) (hk' : IsMults μ' k' val' T')
    (i j : IxA M) (y : GA E n) :
    entA (convK μ k k') i j y = ∑ m : IxA M, ∏ v, ∫ x, fA k k' i j m y v x ∂μ := by
  unfold entA convK
  rw [Finset.prod_congr rfl fun v _ => ent_conv μ (M v) (isMult_cts (hk v)).1 (isMult_cts (hk v)).2
    (isMult_cts (hk' v)).1 (gInf v y) (i v) (j v)]
  rw [Fintype.prod_sum]
  rfl
end PositivityTheory.Rg.BcB.CG.PMul
