-- Prove2me | solution 1 for GlobalTheory.Mem.LiftFin.compat_foldr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:19:05.977057+00:00
-- url     : https://prove2.me/submissions/5ea7a88a-b74d-4ab7-91f1-a4a88611fd54

import Mathlib
import Definitions.hex_44.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOneP
import Definitions.hex_bf.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaKernelLiftConvergesContinuousGrowthDerivStatement
import Definitions.hex_9b.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GelfandOperatorAdjointDecayingStatement
import Definitions.hex_29.hex_29.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemSmoothFunctionsOfClosedRightDerivativesStatement
import Definitions.hex_a5.hex_34.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KernelLiftGelfandInvariantFiniteOfFinite
import Theorems.hex_50.hex_60.Thm_GlobalTheory_Mem_LiftFin_compat_id
import Theorems.hex_45.hex_8e.Thm_GlobalTheory_Mem_LiftFin_Compat_comp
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
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Datum GlobalTheory.Mem.AutSpace GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies GlobalTheory.CuspDecay GlobalTheory.Mem.Lift
open scoped TensorProduct ContDiff Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.LiftFin
variable {D : D7} {θ : InfF D} {V W : HSp D} {M : Type} [AddCommGroup M] [Module ℂ M]
  {κ : M →ₗ[ℂ] (GA D V → GA D W → ℂ)}
variable {μ : Measure (GA D V)} {𝓕 : Set (GA D V)}
namespace GlobalTheory.Mem.LiftFin
theorem _root_.solution (l : List ((GA D W → ℂ) → (GA D W → ℂ))) (hl : ∀ T ∈ l, Compat θ κ μ 𝓕 T) :
    Compat θ κ μ 𝓕 fun φ => l.foldr (fun T acc => T acc) φ := by
  induction l with
  | nil => exact compat_id
  | cons T l ih => exact (hl T List.mem_cons_self).comp (ih fun S hS => hl S (List.mem_cons_of_mem _ hS))
end GlobalTheory.Mem.LiftFin
