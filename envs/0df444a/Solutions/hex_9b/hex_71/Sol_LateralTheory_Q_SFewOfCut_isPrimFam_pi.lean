-- Prove2me | solution 1 for LateralTheory.Q.SFewOfCut.isPrimFam_pi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:49:32.23113+00:00
-- url     : https://prove2.me/submissions/61dee6c6-21f5-49bb-ac4e-8179bae874dc

import Definitions.hex_e1.hex_f1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_LemmaKOfSteps
import Definitions.hex_bc.hex_75.Def_Development_EtaleCohomology_CyclotomicDiscriminants_SFewOfCut

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField NumberField.InfinitePlace IsDedekindDomain UpperTheory.V.KL UpperTheory.V.ZK
open LateralTheory LateralTheory.Q LateralTheory.Q.SFewOfCut
namespace LateralTheory.Q.SFewOfCut
theorem _root_.solution {R A I : Type} [CommRing R] [CommRing A] {m : ℕ}
    (Φ : I → ∀ n : ℕ, Ch A (GL (Fin n) R) (m + 1) →ₗ[A] A) (h : ∀ i, IsPrimFam (Φ i)) :
    IsPrimFam fun n => LinearMap.pi fun i => Φ i n :=
  ⟨fun n z hz => funext fun i => (h i).bdry n z hz, fun n n' hn z hz => funext fun i => (h i).stab n n' hn z hz,
    fun d n z hz => funext fun i => (h i).psi d n z hz⟩
end LateralTheory.Q.SFewOfCut
