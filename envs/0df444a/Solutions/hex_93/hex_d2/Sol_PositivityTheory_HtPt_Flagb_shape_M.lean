-- Prove2me | solution 1 for PositivityTheory.HtPt.Flagb.shape_M
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T02:34:54.9661+00:00
-- url     : https://prove2.me/submissions/abd6569d-6b28-4683-95b6-5d78e80d6fcc

import Mathlib
import Definitions.hex_3a.hex_45.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GrIsGenAt
import Definitions.hex_cb.hex_30.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FlagbAlg
import Theorems.hex_2b.hex_5c.Thm_GlobalTheory_CompanionTheory_Ar_FlagGrGen_exists_coord


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Flagb
open GlobalTheory.CompanionTheory.Ar
variable {o Ω L : Type} [CommRing o] [Field Ω] [Algebra o Ω] {A : Subalgebra o Ω} [AddCommGroup L] [Module Ω L]
namespace PositivityTheory.HtPt.Flagb
theorem _root_.solution (P : L →ₗ[Ω] L) {r : ℕ} (b₀ : Fin r → L) (hb₀ : LinearIndependent Ω b₀)
    (hP : ∀ e, P e ∈ Submodule.span Ω (Set.range b₀))
    (e : Fin r → Ω) (he : ∀ a, e a ≠ 0) :
    ∃ wM : Fin r → Module.Dual Ω L, ∀ (A : Subalgebra o Ω) (N : Submodule A (Module.Dual Ω L)), (∀ w ∈ N, w ∘ₗ P = w) →
      ∀ (c : Fin r → Ω) (n : Module.Basis (Fin r) A N),
        (∀ i, (∀ j < i, (n i).1 (b₀ j) = 0) ∧ (n i).1 (b₀ i) = c i.rev * e i.rev) →
        ∃ bM : Module.Basis (Fin r) A N, ∀ a, ∃ cf : Fin r → Ω, (∀ a', a < a' → cf a' = 0) ∧ cf a = c a ∧
          (bM a).1 = ∑ a', cf a' • wM a' := by
  choose φ h1 h0 using fun i => FlagGrGen.exists_coord hb₀ i
  refine ⟨fun a => e a • (φ a.rev ∘ₗ P), fun A N hN c n hn => ⟨n.reindex Fin.revPerm, fun a => ?_⟩⟩
  refine ⟨fun a' => (n a.rev).1 (b₀ a'.rev) / e a', fun a' h => ?_, ?_, ?_⟩
  · show _ / _ = _
    rw [(hn a.rev).1 _ (Fin.rev_lt_rev.2 h), zero_div]
  · show _ / _ = _
    rw [(hn a.rev).2, Fin.rev_rev, mul_div_cancel_right₀ _ (he a)]
  · rw [Module.Basis.reindex_apply]
    show (n a.rev).1 = _
    set w := (n a.rev).1
    have hw : w ∘ₗ P = w := hN w (n a.rev).2
    have key : ∀ x ∈ Submodule.span Ω (Set.range b₀), w x = ∑ a' : Fin r, w (b₀ a'.rev) * φ a'.rev x := by
      intro x hx
      have : Submodule.span Ω (Set.range b₀) ≤ LinearMap.ker (w - ∑ a' : Fin r, w (b₀ a'.rev) • φ a'.rev) := by
        refine Submodule.span_le.2 ?_
        rintro _ ⟨j, rfl⟩
        show (w - ∑ a' : Fin r, w (b₀ a'.rev) • φ a'.rev) (b₀ j) = 0
        rw [LinearMap.sub_apply, LinearMap.sum_apply, Finset.sum_eq_single j.rev]
        · simp [h1]
        · intro k _ hk
          rw [LinearMap.smul_apply, h0 k.rev j (by rintro rfl; simp at hk), smul_zero]
        · simp
      have h := this hx
      simpa [sub_eq_zero] using h
    ext x
    rw [← hw, LinearMap.comp_apply, hw, key _ (hP x), LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun a' _ => ?_
    have := he a'
    simp only [LinearMap.smul_apply, smul_eq_mul, LinearMap.comp_apply]
    field_simp
end PositivityTheory.HtPt.Flagb
