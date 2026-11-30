-- Prove2me | solution 1 for GlobalTheory.LocGL.IsGenericFor.of_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T05:53:57.561184+00:00
-- url     : https://prove2.me/submissions/eb00fd72-1c94-48ed-ad9a-a9050810ff1d

import Mathlib
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_e3.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AddCharConductorAndHaarIntegersExist
import Definitions.hex_32.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NontrivialTwJacquetOfSurjective
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Matrix MeasureTheory
open scoped Topology
open GlobalTheory GlobalTheory.LocGL
variable {k : Type} [Field k] {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] {N : ℕ}
namespace GlobalTheory.LocGL
namespace IsGenericFor
theorem _root_.solution {ψ : AddChar k Circle} {π : Representation ℂ (GL (Fin N) k) V}
    {σ : Representation ℂ (GL (Fin N) k) W} (h : IsGenericFor ψ π) (φ : π.Equiv σ) : IsGenericFor ψ σ := by
  unfold IsGenericFor at h ⊢
  refine nontrivial_twJacquet_of_surjective (ρ := σ) (σ := π) φ.symm.toLinearEquiv.toLinearMap
    φ.symm.toLinearEquiv.surjective (fun u w => ?_) h
  have e : φ.symm.toLinearEquiv.toLinearMap (σ (u : GL (Fin N) k) w) =
      π u (φ.symm.toLinearEquiv.toLinearMap w) :=
    Representation.IntertwiningMap.isIntertwining σ π φ.symm.toIntertwiningMap (u : GL (Fin N) k) w
  rw [map_sub, LinearMap.map_smul, e]
  exact sub_smul_mem_twKer' π _ _ _ u.2 _
end IsGenericFor
end GlobalTheory.LocGL
