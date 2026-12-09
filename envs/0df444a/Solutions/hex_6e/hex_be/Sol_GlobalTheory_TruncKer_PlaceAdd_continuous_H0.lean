-- Prove2me | solution 1 for GlobalTheory.TruncKer.PlaceAdd.continuous_H0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-09T18:42:57.933499+00:00
-- url     : https://prove2.me/submissions/8ec6a8ec-53cb-4665-81c1-f8faf4c553c6

import Definitions.hex_61.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTypeVec
import Definitions.hex_de.hex_56.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LabesseWaldspurger
import Definitions.hex_16.hex_94.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ConstantTermVanishing
import Definitions.hex_47.hex_9b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointRadical
import Definitions.hex_e0.hex_c7.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspidalNoRadicalFixed
import Definitions.hex_e8.hex_35.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_StandardMaximalParabolic
import Definitions.hex_c5.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CentralizerTensorForms
import Definitions.hex_2d.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IwasawaDecompositionAdelicStatement
import Definitions.hex_41.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TruncationFamilyPlaceAdditive
import Theorems.hex_c3.hex_21.Thm_GlobalTheory_TruncKer_PlaceAdd_isIwasawa
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_e6.hex_75.Thm_GlobalTheory_Doubling_IsIwasawa_continuous_iwAbs
import Theorems.hex_55.hex_f5.Thm_GlobalTheory_Doubling_iwAbs_pos
import Theorems.hex_51.hex_b4.Thm_GlobalTheory_GLDoubling_isIwasawa
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_92.hex_2f.Thm_GlobalTheory_RegSW_HasIw_isIwasawa
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_05.hex_91.Thm_GlobalTheory_TruncKer_WittFrame_IsGood_isCompact
import Theorems.hex_75.hex_ab.Thm_GlobalTheory_TruncKer_continuous_absChi
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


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
noncomputable section
open scoped NNReal
open GlobalTheory GlobalTheory.TruncKer GlobalTheory.TruncKer.PlaceAdd
variable {D : D7} {V : HSp D} {Φ : WittFrame V} {L : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E)}
  {a : GL (Fin V.rank) (TensorProduct D.host.F (AF D.host.F) D.host.E)}
namespace GlobalTheory.TruncKer.PlaceAdd
theorem _root_.solution (hg : Φ.IsGood D.sp.cm L a) : Continuous (H0 Φ (levelAll D.sp.cm.sig V.gram L a)) := by
  have := Doubling.t2Space_adeleRing' (F := D.host.F)
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  exact (NNReal.continuous_coe.comp ((isIwasawa hg i).continuous_iwAbs (Φ.flag0.isClosed_par _ _)
    (continuous_absChi i) hg.isCompact)).log fun x => NNReal.coe_ne_zero.2 (Doubling.iwAbs_pos _ _ x).ne'
end GlobalTheory.TruncKer.PlaceAdd
