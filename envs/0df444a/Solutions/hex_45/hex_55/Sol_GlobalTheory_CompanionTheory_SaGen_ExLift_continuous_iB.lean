-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SaGen.ExLift.continuous_iB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T00:09:37.717937+00:00
-- url     : https://prove2.me/submissions/2a2673d4-5b33-42a7-8c45-b92057905164

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_2d.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSingleV
import Definitions.hex_7c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsContinuousLocalLift
import Theorems.hex_ea.hex_a3.Thm_GlobalTheory_CompanionTheory_SaGen_ExLift_iB_eq_coord
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published Sa2 GlobalTheory.CompanionTheory.SaGen
open scoped TensorProduct Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SaGen GlobalTheory.CompanionTheory.SaGen.ExLift
variable {F E K : Type} [Field F] [NumberField F] [Field E] [Algebra F E] [Field K] [Algebra F K]
  [TopologicalSpace K]
namespace GlobalTheory.CompanionTheory.SaGen.ExLift
theorem _root_.solution [IsTopologicalRing K] [Module.Finite F E] (P : PlaceMap F K) :
    Continuous (iB P : K ⊗[F] E →ₗ[F] AF F ⊗[F] E) := by
  haveI : IsModuleTopology K (K ⊗[F] E) := ⟨rfl⟩
  haveI : IsModuleTopology (AF F) (AF F ⊗[F] E) := ⟨rfl⟩
  haveI : ContinuousAdd (K ⊗[F] E) := IsModuleTopology.toContinuousAdd K _
  haveI : ContinuousAdd (AF F ⊗[F] E) := IsModuleTopology.toContinuousAdd (AF F) _
  let b := Module.finBasis F E
  have h1 : Continuous (Algebra.TensorProduct.basis K b).equivFun.toLinearMap :=
    IsModuleTopology.continuous_of_linearMap _
  have h2 : Continuous (Algebra.TensorProduct.basis (AF F) b).equivFun.symm.toLinearMap :=
    IsModuleTopology.continuous_of_linearMap _
  have h3 : Continuous fun y : K ⊗[F] E =>
      (fun k => P.inj ((Algebra.TensorProduct.basis K b).equivFun y k) : Fin _ → AF F) :=
    continuous_pi fun k => P.cont_inj.comp ((continuous_apply k).comp h1)
  have h4 := h2.comp h3
  convert h4 using 1
  funext y
  exact iB_eq_coord P b y
end GlobalTheory.CompanionTheory.SaGen.ExLift
