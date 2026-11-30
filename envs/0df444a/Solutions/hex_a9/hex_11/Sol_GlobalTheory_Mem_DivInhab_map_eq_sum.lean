-- Prove2me | solution 1 for GlobalTheory.Mem.DivInhab.map_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T06:29:31.394602+00:00
-- url     : https://prove2.me/submissions/7b5aea17-0649-433d-8473-88ca3924166c

import Mathlib
import Definitions.hex_0b.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NuInRange
import Definitions.hex_4d.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoordMapBasisFun
import Definitions.hex_22.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LatticeEmbeddingMemUnitGroup

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField Matrix
open scoped ComplexOrder
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.DivInhab
variable {K V M ι : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup M] [Module ℂ M] [Fintype ι]
  {σ : K →+* ℂ} (e : V →ₛₗ[σ] M) (b : Module.Basis ι K V)
namespace GlobalTheory.Mem.DivInhab
theorem _root_.solution (x : V) : e x = ∑ i, σ (b.repr x i) • e (b i) := by
  conv_lhs => rw [← b.sum_repr x]
  rw [map_sum]
  exact Finset.sum_congr rfl (fun i _ => LinearMap.map_smulₛₗ e _ _)
end GlobalTheory.Mem.DivInhab
