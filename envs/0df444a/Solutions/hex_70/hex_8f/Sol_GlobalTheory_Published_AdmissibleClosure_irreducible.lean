-- Prove2me | solution 1 for GlobalTheory.Published.AdmissibleClosure.irreducible
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T01:38:04.997545+00:00
-- url     : https://prove2.me/submissions/21a8e3ae-d351-4d45-b96a-6f2efe7990a1

import Mathlib
import Definitions.hex_0c.hex_31.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedType
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_61.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsKStableOnKFiniteVectors
import Definitions.hex_ae.hex_58.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IsAdmissibleSubOfFiniteDimensional
import Theorems.hex_6c.hex_3b.Thm_GlobalTheory_GKModule_mem_UJset_of_mem_Kset
import Theorems.hex_81.hex_c0.Thm_GlobalTheory_GKModule_dRep_mem_of_isClosed
import Theorems.hex_9c.hex_34.Thm_GlobalTheory_GKModule_starProjection_comm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta Matrix
open GlobalTheory.SmoothGlob (lieSet)
open scoped ContDiff
open GlobalTheory GlobalTheory.Published
open GlobalTheory.GKModule
variable {n : ℕ} {ε : Fin n → Bool}
namespace GlobalTheory.Published
namespace AdmissibleClosure
theorem _root_.solution (h : AdmissibleClosure) {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
    (hU : IsURepOn (UJset ε) σ) {V : Submodule ℂ H} (hV : IsGKSub ε σ V) (hA : IsAdmissibleSub ε σ V)
    (hirr : ∀ V' ≤ V, IsGKSub ε σ V' → V' = ⊥ ∨ V' = V) {W : Submodule ℂ H} (hc : IsClosed (W : Set H))
    (hle : W ≤ V.topologicalClosure) (hW : ∀ g ∈ UJset ε, ∀ w ∈ W, σ g w ∈ W) :
    W = ⊥ ∨ W = V.topologicalClosure := by
  have hsub : IsGKSub ε σ (V ⊓ W) :=
    ⟨fun v hv => hV.smooth v hv.1, fun v hv => hV.kFin v hv.1,
      fun k hk v hv => ⟨hV.kStable k hk v hv.1, hW k (mem_UJset_of_mem_Kset hk) v hv.2⟩,
      fun X hX v hv => ⟨hV.lieStable X hX v hv.1, dRep_mem_of_isClosed hc hW hX hv.2⟩⟩
  rcases hirr _ inf_le_left hsub with h0 | h1
  · left
    have : CompleteSpace W := hc.completeSpace_coe
    have hperp : V ≤ Wᗮ := fun v hv => by
      obtain ⟨S, hS, hvS, hSK⟩ := hV.kFin v hv
      have hPW := W.starProjection_apply_mem v
      have hfin : IsKFin ε σ (W.starProjection v) := by
        refine ⟨S.map (W.starProjection : H →ₗ[ℂ] H), inferInstance, ⟨v, hvS, rfl⟩, ?_⟩
        rintro k hk _ ⟨x, hx, rfl⟩
        exact ⟨σ k x, hSK k hk x hx, starProjection_comm hU hW hk x⟩
      have hmem : W.starProjection v ∈ V ⊓ W := ⟨(h n ε H σ hU V hV hA).2 _ (hle hPW) hfin, hPW⟩
      rw [h0, Submodule.mem_bot] at hmem
      exact (Submodule.starProjection_apply_eq_zero_iff W).1 hmem
    have hcl : V.topologicalClosure ≤ Wᗮ := V.topologicalClosure_minimal hperp W.isClosed_orthogonal
    exact (W.orthogonal_disjoint).eq_bot_of_le (hle.trans hcl)
  · exact Or.inr (le_antisymm hle (V.topologicalClosure_minimal (inf_eq_left.1 h1) hc))
end AdmissibleClosure
end GlobalTheory.Published
