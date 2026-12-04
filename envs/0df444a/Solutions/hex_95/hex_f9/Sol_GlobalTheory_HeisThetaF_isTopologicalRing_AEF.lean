-- Prove2me | solution 1 for GlobalTheory.HeisThetaF.isTopologicalRing_AEF
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-03T16:02:45.705926+00:00
-- url     : https://prove2.me/submissions/6a09b911-db7e-4720-bbdf-a0238669f48a

import Mathlib
import Definitions.hex_ad.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfPartFPlaceIdem
import Definitions.hex_68.hex_e8.Def_GroundTheory_GlobalFields_TateThesis_NoSmallSubgroups
import Definitions.hex_e1.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaFunctionHeisenbergInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF
noncomputable section
open GlobalTheory GlobalTheory.HeisThetaF
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E} {nS nT : ℕ} {JS : Matrix (Fin nS) (Fin nS) E} {JT : Matrix (Fin nT) (Fin nT) E} {xi0 : E}
theorem solution : IsTopologicalRing (AEF F E) := by
  have h1 : IsModuleTopology (AF F) (AEF F E) := ⟨rfl⟩
  have h2 : Module.Finite F E := Module.Finite.of_restrictScalars_finite ℚ F E
  have h3 : Module.Finite (AF F) (AEF F E) := inferInstance
  exact IsModuleTopology.isTopologicalRing (AF F) (AEF F E)
