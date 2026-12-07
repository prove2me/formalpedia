-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LamUnr.continuous_of_isUnramifiedChar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:53:19.868276+00:00
-- url     : https://prove2.me/submissions/23c90876-4ea0-4c7e-a486-c905280ae1c2

import Mathlib
import Definitions.hex_7b.hex_6e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_REALTH
import Definitions.hex_7a.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GluePlaces
import Definitions.hex_45.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedNormalizationLambda
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_8b.hex_04.Thm_GlobalTheory_Mem_PosDirichlet_congr
import Theorems.hex_8c.hex_a5.Thm_GroundTheory_Automorphic_UnitaryRep_continuous_of_continuousAt_one
import Theorems.hex_da.hex_ea.Thm_GroundTheory_LocalField_isOpen_unitFiltrationUnits


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th ComplexConjugate
open GroundTheory.Automorphic.GodementSection (localChar)
open scoped NumberField.AdeleRing ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LamUnr
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
namespace GlobalTheory.CompanionTheory.LamUnr
theorem _root_.solution {μ : Fˣ →* ℂˣ} (hu : IsUnramifiedChar μ) : Continuous μ := by
  refine continuous_of_continuousAt_one μ ?_
  have hop : (unitFiltrationUnits F 0 : Set Fˣ) ∈ nhds (1 : Fˣ) :=
    (isOpen_unitFiltrationUnits 0).mem_nhds (Subgroup.one_mem _)
  refine ContinuousAt.congr (f := fun _ => (1 : ℂˣ)) continuousAt_const ?_
  filter_upwards [hop] with x hx
  rw [show μ x = 1 from hu hx]
end GlobalTheory.CompanionTheory.LamUnr
