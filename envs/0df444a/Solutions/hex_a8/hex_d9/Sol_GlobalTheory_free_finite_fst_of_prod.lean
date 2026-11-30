-- Prove2me | solution 1 for GlobalTheory.free_finite_fst_of_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T13:25:58.969031+00:00
-- url     : https://prove2.me/submissions/9ecf09fd-c303-4b41-a2b5-72055881d3cf

import Mathlib
import Definitions.hex_82.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntCastTraceEqTraceQuotientOfMem
import Theorems.hex_c9.hex_8d.Thm_GlobalTheory_isLocalRing_zmod_primePow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution (l b : ℕ) [Fact l.Prime] (M N : Type) [AddCommGroup M] [AddCommGroup N]
    [Module (ZMod (l ^ b)) M] [Module (ZMod (l ^ b)) N] [Module.Free (ZMod (l ^ b)) (M × N)]
    [Module.Finite (ZMod (l ^ b)) (M × N)] :
    Module.Free (ZMod (l ^ b)) M ∧ Module.Finite (ZMod (l ^ b)) M := by
  rcases eq_or_ne b 0 with rfl | hb
  · haveI : Subsingleton (ZMod (l ^ 0)) := by rw [pow_zero]; infer_instance
    haveI : Subsingleton M := by
      refine ⟨fun x y => ?_⟩
      rw [← one_smul (ZMod (l ^ 0)) x, ← one_smul (ZMod (l ^ 0)) y, Subsingleton.elim (1 : ZMod (l ^ 0)) 0,
        zero_smul, zero_smul]
    exact ⟨inferInstance, inferInstance⟩
  haveI := isLocalRing_zmod_primePow l b hb
  haveI : Module.Projective (ZMod (l ^ b)) M :=
    Module.Projective.of_split (LinearMap.inl _ M N) (LinearMap.fst _ M N) (by ext; simp)
  haveI : Module.Finite (ZMod (l ^ b)) M :=
    Module.Finite.of_surjective (LinearMap.fst _ M N) LinearMap.fst_surjective
  exact ⟨Module.free_of_flat_of_isLocalRing, inferInstance⟩
end GlobalTheory
