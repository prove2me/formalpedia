-- Prove2me | solution 1 for ModelDimension.Alg.approx_smooth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T18:32:43.102103+00:00
-- url     : https://prove2.me/submissions/73c5eb96-dd45-4a51-a603-0c1739ce1fd2

import Mathlib
import Definitions.hex_a5.hex_15.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_EventuallyRoot
import Definitions.hex_fd.hex_fc.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_IsAlgebraicStd
import Theorems.hex_1e.hex_1f.Thm_ModelDimension_Alg_approx_std

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Filter Topology
open ModelDimension ModelDimension.Alg
namespace ModelDimension.Alg
theorem _root_.solution {F K : Type} [Field F] [NormedField K] [Algebra F K] (hH : HenselN K) {π : K} (h0 : π ≠ 0)
    (h1 : ‖π‖ < 1) (hD : Dense {x : K | IsAlgebraic F x}) {R : Type} [CommRing R] [IsDomain R] [Algebra F R]
    [Algebra.Smooth F R] (ψ : R →ₐ[F] K) (S : Finset R) (ε : ℝ) (hε : 0 < ε) (g : R)
    (hg : g ≠ 0) : ∃ ψ' : R →ₐ[F] K, (∀ x, IsAlgebraic F (ψ' x)) ∧ (∀ s ∈ S, ‖ψ' s - ψ s‖ < ε) ∧ ψ' g ≠ 0 := by
  classical
  haveI : (RingHom.ker ψ).IsPrime := RingHom.ker_isPrime _
  haveI : Algebra.IsSmoothAt F (RingHom.ker ψ) := by
    unfold Algebra.IsSmoothAt
    infer_instance
  obtain ⟨f, hf, n, _, _, _⟩ := Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := F) (p := RingHom.ker ψ)
  have hψf : ψ f ≠ 0 := hf
  have hf0 : f ≠ 0 := fun h => hψf (by rw [h, map_zero])
  have hle : Submonoid.powers f ≤ nonZeroDivisors R := powers_le_nonZeroDivisors_of_noZeroDivisors hf0
  haveI : IsDomain (Localization.Away f) := IsLocalization.isDomain_localization hle
  have hinj : Function.Injective (algebraMap R (Localization.Away f)) := IsLocalization.injective _ hle
  let ψ₁ : Localization.Away f →ₐ[F] K := IsLocalization.Away.liftAlgHom f (f := ψ) hψf.isUnit
  have hψ₁ : ∀ s, ψ₁ (algebraMap R _ s) = ψ s := fun s => by simp [ψ₁]
  obtain ⟨ψ', ha, hs, hg'⟩ := approx_std (n := n) hH h0 h1 hD ψ₁ (S.image (algebraMap R _)) ε hε (algebraMap R _ g)
    ((map_ne_zero_iff _ hinj).2 hg)
  refine ⟨ψ'.comp (IsScalarTower.toAlgHom F R _), fun x => ha _, fun s h => ?_, hg'⟩
  rw [← hψ₁]
  exact hs _ (Finset.mem_image_of_mem _ h)
end ModelDimension.Alg
