-- Prove2me | solution 1 for GlobalTheory.TraceClassRank.span_map_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T05:29:59.976027+00:00
-- url     : https://prove2.me/submissions/e9322469-1821-416a-b23e-e6055457bce6

import Mathlib
import Definitions.hex_ea.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ThetaSeriesTies
import Definitions.hex_47.hex_ef.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ResidueInjectivityAt
import Definitions.hex_ca.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SplitOffBadOfSuppSplitOff
import Definitions.hex_37.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NablaDeltaOperatorLatticePreserved
import Definitions.hex_d0.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeExtensionAlongFieldEmbeddingDuals
import Definitions.hex_e2.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DualFrLatticeHolds
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_14.hex_05.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_SecondStepGluing
import Definitions.hex_98.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KernelSpanOverClasses
import Theorems.hex_31.hex_49.Thm_Formalism_DivisionValues_StepBAux_span_image


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TraceClassRank
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.L2.Indef Formalism.L2.Indef.Tree
open Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT
open GlobalTheory.FormTies GlobalTheory.OnTies
open Formalism.HermitianLatticesTheory (localization₂)
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {K : Type} [Field K] [NumberField K] {n n' : ℕ}
namespace GlobalTheory.TraceClassRank
theorem _root_.solution (e : (Fin n → K) →ₗ[K] (Fin n' → K)) {A B : Submodule (𝓞 K) (Fin n → K)}
    (h : Submodule.span K (A : Set (Fin n → K)) = Submodule.span K (B : Set (Fin n → K))) :
    Submodule.span K (A.map (e.restrictScalars (𝓞 K)) : Set (Fin n' → K)) =
      Submodule.span K (B.map (e.restrictScalars (𝓞 K)) : Set (Fin n' → K)) := by
  rw [Submodule.map_coe, Submodule.map_coe, LinearMap.coe_restrictScalars, Submodule.span_image, Submodule.span_image, h]
end GlobalTheory.TraceClassRank
