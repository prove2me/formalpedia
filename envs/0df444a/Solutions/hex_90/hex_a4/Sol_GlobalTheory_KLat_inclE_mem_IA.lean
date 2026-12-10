-- Prove2me | solution 1 for GlobalTheory.KLat.inclE_mem_IA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-10T14:48:44.135475+00:00
-- url     : https://prove2.me/submissions/84665cc1-0f25-485b-a433-8a0cca44c23f

import Mathlib
import Definitions.hex_dd.hex_88.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SplitPart
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_49.hex_08.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_LevChiEqOne
import Definitions.hex_c9.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_StrongApproximationDecomposition
import Definitions.hex_92.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicConjugateCharacterStandardForms
import Definitions.hex_b7.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StepZeroTwistReferenceTupleEqId
import Definitions.hex_7b.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ChartLevelsKeepStandardLattice
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Forms Formalism.UG
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.MixPer GlobalTheory.Core.Rk GlobalTheory.AdForm
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.KJInf Formalism.L2.Ker
open GlobalTheory.SeeSaw GlobalTheory.Unf
noncomputable section
open GlobalTheory GlobalTheory.KLat
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.KLat
theorem _root_.solution (r : 𝓞 E) : inclE (F := F) (FiniteAdeleRing (𝓞 F) F) (r : E) ∈ IA F E :=
  Subring.subset_closure (Or.inl ⟨⟨(r : E), ⟨r, rfl⟩⟩, rfl⟩)
end GlobalTheory.KLat
