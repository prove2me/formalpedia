-- Prove2me | solution 1 for GlobalTheory.FinComm.pure_update
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:14:10.530832+00:00
-- url     : https://prove2.me/submissions/430ab5f6-ba94-44f2-8fc5-520b9e59ddd7

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_1e.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepPureTensorLocalStatement
import Definitions.hex_8d.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalPointModelEvalStatement
import Definitions.hex_59.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PureTensorMemSchwartzAdelicStatement
import Definitions.hex_eb.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardCharContinuousNontrivialStatement
import Definitions.hex_34.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalSpanTranslatesOfNonzeroSchwartzStatement
import Definitions.hex_49.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepLatticeScalarActionStatement
import Definitions.hex_7b.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepScalarCharOfSignatureStatement
import Definitions.hex_83.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocPt
import Definitions.hex_20.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzPreservingOperatorLocalStructure
import Theorems.hex_87.hex_c9.Thm_GlobalTheory_FinComm_finite_mulSupport
import Theorems.hex_6d.hex_6e.Thm_GlobalTheory_AutMult_IsRestrTensor_finite_mulSupport
import Theorems.hex_7c.hex_64.Thm_GlobalTheory_FinComm_VacLaw_finite_mulSupport
import Theorems.hex_44.hex_d8.Thm_GlobalTheory_QuadSymbol_AlmostNorm_finite_mulSupport
import Theorems.hex_0a.hex_42.Thm_GlobalTheory_SplitCentral_hfin
import Theorems.hex_ea.hex_0f.Thm_GroundTheory_Automorphic_Reduction_HasFiniteContent_finite_mulSupport


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped Classical
open GlobalTheory GlobalTheory.FinComm
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
namespace GlobalTheory.FinComm
theorem _root_.solution (f : SInf F κ) (φ : ∀ u : Pl F, (κ → Fv F u) → ℂ) (hφ : ∀ᶠ u in cofinite, φ u = indO u)
    (v : Pl F) (g : (κ → Fv F v) → ℂ) (x : κ → AF F) :
    pure f (Function.update φ v g) x = g (fun i => evFin F v (x i)) *
      (f (fun i => evI F (x i)) * ∏ᶠ (u) (_ : u ≠ v), φ u (fun i => evFin F u (x i))) := by
  have hφ' : ∀ᶠ u in cofinite, Function.update φ v g u = indO u := by
    filter_upwards [hφ, (Set.finite_singleton v).compl_mem_cofinite] with u hu hv
    rw [Function.update_of_ne hv, hu]
  have hfin := finite_mulSupport _ hφ' x
  unfold GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.pure
  rw [← mul_finprod_cond_ne v hfin, Function.update_self]
  have : (∏ᶠ (u) (_ : u ≠ v), Function.update φ v g u (fun i => evFin F u (x i))) =
      ∏ᶠ (u) (_ : u ≠ v), φ u (fun i => evFin F u (x i)) :=
    finprod_congr fun u => finprod_congr fun hu => by rw [Function.update_of_ne hu]
  rw [this]
  ring
end GlobalTheory.FinComm
