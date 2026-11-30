-- Prove2me | solution 1 for GlobalTheory.FunctorialityH2.phi_natural
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:10:14.976323+00:00
-- url     : https://prove2.me/submissions/28b2103e-78b9-4ad1-a072-e92c414e786c

import Mathlib
import Definitions.hex_09.hex_e1.Def_Formalism_WachLatticeTwists_LatticeDualFibres_FibreDualStable
import Definitions.hex_22.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BijectiveOfRetract
import Theorems.hex_88.hex_42.Thm_GlobalTheory_FunctorialityH2_map_H2_comp
import Theorems.hex_c2.hex_51.Thm_GlobalTheory_FunctorialityH2_phi_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.Gal Formalism.RepresentationBoundsCohomology.LOC
open GlobalTheory GlobalTheory.FunctorialityH2
variable {O : Type} [CommRing O] [TopologicalSpace O] [IsTopologicalRing O]
  {G : Type} [Group G] [TopologicalSpace G] (ε : G →* Oˣ)
variable (z : H2 (twist ε O))
namespace GlobalTheory.FunctorialityH2
theorem _root_.solution (M M' : Type) [AddCommGroup M] [Module O M] [TopologicalSpace M]
    [IsTopologicalAddGroup M] [ContinuousConstSMul O M] [ContinuousSMul O M]
    [AddCommGroup M'] [Module O M'] [TopologicalSpace M']
    [IsTopologicalAddGroup M'] [ContinuousConstSMul O M'] [ContinuousSMul O M']
    (f : M →ₗ[O] M') (hf : Continuous f) (hfe : ∀ g m, f (twist ε M g m) = twist ε M' g (f m))
    (m : M) : mapH2 (twist ε M) (twist ε M') f hf hfe (phi ε z M m) = phi ε z M' (f m) := by
  rw [phi_apply, phi_apply, ← LinearMap.comp_apply,
    ← map_H2_comp (twist ε O) (twist ε M) (twist ε M') _ (cont_span M m) (span_twist ε M m) f hf hfe
      (hf.comp (cont_span M m)) (fun g a => by simp only [LinearMap.comp_apply, span_twist, hfe])]
  exact congrArg (fun L : H2 (twist ε O) →ₗ[O] H2 (twist ε M') => L z)
    (map_H2_congr _ _ (LinearMap.ext fun a => by simp) _ _ _ _)
end GlobalTheory.FunctorialityH2
