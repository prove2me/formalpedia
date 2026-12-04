-- Prove2me | solution 1 for GlobalTheory.LeviAt.embAt_projAt_mem_parab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T16:20:25.196198+00:00
-- url     : https://prove2.me/submissions/2f98c906-359a-4be9-aa9b-eb5f455cf627

import Mathlib
import Definitions.hex_61.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTypeVec
import Definitions.hex_de.hex_56.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LabesseWaldspurger
import Definitions.hex_16.hex_94.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ConstantTermVanishing
import Definitions.hex_b6.hex_0a.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ParabolicLeviDecomposition
import Definitions.hex_e8.hex_35.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_StandardMaximalParabolic
import Definitions.hex_c5.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CentralizerTensorForms
import Definitions.hex_47.hex_9b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointRadical
import Definitions.hex_e0.hex_c7.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspidalNoRadicalFixed
import Definitions.hex_5c.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsUniqueIsProdMeasureFinAway
import Definitions.hex_dd.hex_96.Def_Development_AbelianVarietyTheory_Definitions_Foundations_WittIndexEqZeroIff
import Definitions.hex_5d.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingProjection
import Theorems.hex_a2.hex_08.Thm_GlobalTheory_Cusp_mapH_mem_parab
import Theorems.hex_88.hex_4c.Thm_GlobalTheory_Cusp_mem_parab_of_adelic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.AutMult Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots (IsTestData PPol Tor Phi PhiOK PhiReal ellKernel Gap NoFixed IsLatticeConj GeomExpansion EllipticPart TraceEq)
open GlobalTheory.PRep (IsAdmissible)
open GlobalTheory.TrMult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Chamber GlobalTheory.TruncKer GlobalTheory.Cusp
open GlobalTheory GlobalTheory.LeviAt
namespace GlobalTheory.LeviAt
theorem _root_.solution {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E]
    [Algebra F E] (hc : CMData F E) (V : HSpace E) (W : Submodule E V.V) (S : Finset (HeightOneSpectrum (𝓞 F)))
    (t : GAd hc.sig V.gram) (ht : t ∈ GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups.parab hc V (AF F) W) :
    embAt hc.sig V.gram S (projAt hc.sig V.gram S t) ∈ GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups.parab hc V (AF F) W := by
  have h := mem_atPts.1 (embAt_mem hc.sig V.gram S (projAt hc.sig V.gram S t))
  refine mem_parab_of_adelic (fun w => ?_) fun v => ?_
  · rw [mem_finPts_iff_forall.1 h.1 w]; exact one_mem _
  · by_cases hv : v ∈ S
    · rw [proj_embAt hc.sig V.gram S _ ⟨v, hv⟩]
      exact mapH_mem_parab (evFin F v) ht
    · rw [h.2 v hv]; exact one_mem _
end GlobalTheory.LeviAt
