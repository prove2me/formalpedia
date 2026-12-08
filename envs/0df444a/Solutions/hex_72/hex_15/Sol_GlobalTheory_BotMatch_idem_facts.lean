-- Prove2me | solution 1 for GlobalTheory.BotMatch.idem_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-08T17:07:42.909922+00:00
-- url     : https://prove2.me/submissions/3cef4c76-563c-47d9-a0f3-ed74e2a6ae69

import Mathlib
import Definitions.hex_81.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzEqPureTensorOfFiniteSlicesStatement
import Definitions.hex_d3.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergStableRelationOfVacuaStatement
import Definitions.hex_d1.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchroedingerFixedFunctionsProportionalOfSelfDualStatement
import Definitions.hex_5c.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGaussianDatumFlippedFiniteTensorBigRoute
import Definitions.hex_59.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulMemScLatOfMem
import Definitions.hex_e9.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatPtLeClosureAndSelfDual
import Definitions.hex_45.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewGramInrInl
import Definitions.hex_8f.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfPartAlgebraMapLiftV
import Definitions.hex_84.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoxGraphGraphHeis
import Definitions.hex_4b.hex_a7.Def_Development_AutomorphicArithmetic_LocalEmbeddings_BotPure
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_38.hex_0c.Thm_Formalism_HC_Der_cm
import Theorems.hex_86.hex_06.Thm_GlobalTheory_AdIdem_idempotent_mem_intAE
import Theorems.hex_14.hex_1d.Thm_GlobalTheory_BigDat_infPart_algebraMap_liftV
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory Matrix
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.VacAny
open GlobalTheory.FunObj GlobalTheory.StdFrames GlobalTheory.BigNZ GlobalTheory.AdelicU GlobalTheory.WeilM
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chars Rep Acts SInf At latAtV realAd evI)
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.BotMatch
open GlobalTheory.LatVac (liftV)
variable {D : D7} {S T : HSp D} {n k : ℕ} (m : Matrix (Fin n) (Fin k) (AE D) ≃ₗ[AE D] WO S T) (Λ : AddSubgroup (WO S T))
variable {ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)} {ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)}
variable {Xs : Spc D.host.F D.host.E n} {Ws : Spc D.host.F D.host.E k} (Mo : Model D.sp.cm.sig Xs Ws)
namespace GlobalTheory.BotMatch
theorem _root_.solution {v : Pl D.host.F} {a : AE D} (ha : IsSplitIdem D a)
    (hsum : a + cA D a = algebraMap (AF D.host.F) (AE D) (liftV v 1)) :
    a * a = a ∧ cA D a * cA D a = cA D a ∧ a * algebraMap (AF D.host.F) (AE D) (liftV v 1) = a ∧
      cA D a * algebraMap (AF D.host.F) (AE D) (liftV v 1) = cA D a ∧ finPart D a ∈ intAE D ∧ finPart D (cA D a) ∈ intAE D ∧
      infPart D a = 0 := by
  obtain ⟨haa, hac, -⟩ := ha
  have hcc : cA D a * cA D a = cA D a := by rw [← map_mul, haa]
  have hca : cA D a * a = 0 := by rw [mul_comm, hac]
  have h1 : a * algebraMap (AF D.host.F) (AE D) (liftV v 1) = a := by rw [← hsum, mul_add, haa, hac, add_zero]
  refine ⟨haa, hcc, h1, by rw [← hsum, mul_add, hca, hcc, zero_add],
    GlobalTheory.AdIdem.idempotent_mem_intAE D _ (by rw [← map_mul, haa]), GlobalTheory.AdIdem.idempotent_mem_intAE D _ (by rw [← map_mul, hcc]), ?_⟩
  rw [← h1, map_mul, GlobalTheory.BigDat.infPart_algebraMap_liftV, mul_zero]
end GlobalTheory.BotMatch
