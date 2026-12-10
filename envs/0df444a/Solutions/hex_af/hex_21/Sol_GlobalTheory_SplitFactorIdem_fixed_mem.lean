-- Prove2me | solution 1 for GlobalTheory.SplitFactorIdem.fixed_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T04:47:54.695654+00:00
-- url     : https://prove2.me/submissions/12618aaa-e473-4d54-b66f-4af90d3b59ac

import Definitions.hex_61.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTypeVec
import Definitions.hex_de.hex_56.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LabesseWaldspurger
import Definitions.hex_16.hex_94.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ConstantTermVanishing
import Definitions.hex_b6.hex_0a.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ParabolicLeviDecomposition
import Definitions.hex_e8.hex_35.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_StandardMaximalParabolic
import Definitions.hex_c5.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CentralizerTensorForms
import Definitions.hex_17.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EllipticTraceFromModelStatement
import Definitions.hex_02.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsotropicIdempotentOfSplitFactor
import Theorems.hex_08.hex_90.Thm_GlobalTheory_SplitFactorIdem_exists_coord
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_48.hex_9f.Thm_GlobalTheory_DualPairCompare_exists_coord
import Theorems.hex_8d.hex_fe.Thm_GlobalTheory_LocSpan_exists_coord
import Theorems.hex_be.hex_bc.Thm_GlobalTheory_SelfDualGenus_exists_coord
import Theorems.hex_7a.hex_08.Thm_GlobalTheory_SplitCoord_exists_coord
import Theorems.hex_cc.hex_da.Thm_GlobalTheory_SplitOffPlaces_exists_coord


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
open GlobalTheory.TruncKer GlobalTheory.IndefiniteRowSideFullHecke.NonFieldTypeVanishingAlt GlobalTheory.Chamber GlobalTheory.Cusp
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.SplitFactorIdem
open GlobalTheory.IndefiniteRowSideFullHecke.CentralizerTensorForms
variable {F E : Type} [Field F] [Field E] [Algebra F E]
namespace GlobalTheory.SplitFactorIdem
theorem _root_.solution {σ : E →ₐ[F] E} (hq : IsQuadInvol F E σ) {x : E} (hx : σ x = x) :
    x ∈ Set.range (algebraMap F E) := by
  by_contra hx'
  obtain ⟨e, he⟩ := hq.ne_id
  obtain ⟨u, v, rfl⟩ := exists_coord hq.finrank_eq hx' e
  apply he
  rw [map_add, AlgHom.commutes, map_smul, hx]
end GlobalTheory.SplitFactorIdem
