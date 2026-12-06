-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Act.C5.CoordK.rr_fix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:02:05.065644+00:00
-- url     : https://prove2.me/submissions/b2481857-6dc9-432b-a741-3b3611b1a766

import Definitions.hex_f0.hex_35.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_RationalCoordinates_RationalCoordinateCountability_ContinuousFrameUM
import Definitions.hex_94.hex_54.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_RationalCoordinates_RationalCoordinateCountability_CountableProdSub
import Definitions.hex_19.hex_48.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_SectionSumIntegralExpand
import Definitions.hex_3a.hex_0f.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_FirstChernHodgeTateFacts
import Definitions.hex_23.hex_d7.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_RationalCoordinates_RationalCoordinateCountability_CountableRatV
import Theorems.hex_f8.hex_7c.Thm_PositivityTheory_SiegelWeilFormula_Act_C5_CoordK_fix_mul
import Theorems.hex_f8.hex_0e.Thm_PositivityTheory_SiegelWeilFormula_Act_C5_fix_cM
import Theorems.hex_81.hex_33.Thm_PositivityTheory_SiegelWeilFormula_Act_C5_fix_sM


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal ENNReal Matrix Classical ComplexOrder
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open GlobalTheory.Doubling (absE)
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Act PositivityTheory.SiegelWeilFormula.Act.C5 PositivityTheory.SiegelWeilFormula.Act.C5.CoordK
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {d : SD σ} {R : RD d} {L : LD d}
variable {nb : nA σ d.Y d.b → d.G} {uM : (Fin L.n → AE F E) → d.G} {nb' : nA σ L.Y L.b → G2 σ L.Y} {w₁ : d.G}
  {cM : (Fin L.n → AE F E) × AF F → d.G} {δ : E}
namespace PositivityTheory.SiegelWeilFormula.Act.C5.CoordK
theorem _root_.solution (h : Hyp L nb uM nb' w₁ cM δ) (r : Fin L.n → AE F E) (s : AF F) (k) :
    inFrame d.b (sM R L r * cM (0, s)) k (Sum.inl L.i₀) =
      (1 : Matrix (Fin d.n ⊕ Fin d.n) (Fin d.n ⊕ Fin d.n) (AE F E)) k (Sum.inl L.i₀) :=
  fix_mul (L := L) (fix_sM r) (fix_cM h (0, s)) k
end PositivityTheory.SiegelWeilFormula.Act.C5.CoordK
