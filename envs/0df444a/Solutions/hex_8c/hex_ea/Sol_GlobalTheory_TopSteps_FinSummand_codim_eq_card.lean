-- Prove2me | solution 1 for GlobalTheory.TopSteps.FinSummand.codim_eq_card
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:37:37.368487+00:00
-- url     : https://prove2.me/submissions/e6871cf3-aec1-42c2-ada1-f2391aa8c1fa

import Mathlib
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_bc.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoboundaryMemBlochKatoCocycles
import Definitions.hex_04.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NatCastPowNeZero
import Definitions.hex_66.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankSplit
import Definitions.hex_35.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsComplOfSaturated
import Definitions.hex_eb.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvariantsStableLatticeModIrreducibleEqBot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TopSteps GlobalTheory.TopSteps.FinSummand
open Module TensorProduct
open GlobalTheory.AdmLoc Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
theorem solution {L M : Type} [Field L] [AddCommGroup M] [Module L M] (F : ℤ → Submodule L M)
    (U : Submodule L M) [FiniteDimensional L U] (anti : Antitone F) (hle : ∀ a, F a ≤ U)
    (exh : ∀ x ∈ U, ∃ a, x ∈ F a) (J : Multiset ℤ)
    (h : ∀ a, (finrank L (F a) : ℤ) - finrank L (F (a + 1)) = (J.count a : ℤ)) (c : ℤ) :
    (finrank L U : ℤ) - finrank L (F c) = (Multiset.card (J.filter (· < c)) : ℤ) := by
  classical
  obtain ⟨s, hs⟩ : U.FG := Module.Finite.iff_fg.1 inferInstance
  have hm : ∀ x : s, ∃ a, (x : M) ∈ F a := fun x => exh x (hs ▸ Submodule.subset_span x.2)
  choose f hf using hm
  obtain ⟨b₁, hb₁⟩ := (Set.finite_range f).bddBelow
  obtain ⟨b₂, hb₂⟩ := J.toFinset.bddBelow
  have hb : F (min (min b₁ b₂) c) = U := by
    refine le_antisymm (hle _) ?_
    rw [← hs, Submodule.span_le]
    intro x hx
    exact anti ((min_le_left _ _).trans ((min_le_left _ _).trans (hb₁ ⟨⟨x, hx⟩, rfl⟩))) (hf ⟨x, hx⟩)
  have key : ∀ a, min (min b₁ b₂) c ≤ a →
      (finrank L U : ℤ) - finrank L (F a) = (Multiset.card (J.filter (· < a)) : ℤ) := by
    intro a ha
    induction a, ha using Int.le_induction with
    | base =>
      rw [hb, sub_self, Multiset.filter_eq_nil.2]
      · simp
      · intro u hu
        have : b₂ ≤ u := hb₂ (by simpa using hu)
        have h1 := min_le_left (min b₁ b₂) c
        have h2 := min_le_right b₁ b₂
        omega
    | succ a _ ih =>
      have h1 : J.filter (· < a + 1) = J.filter (· < a) + J.filter (a = ·) := by
        ext u
        simp only [Multiset.count_add, Multiset.count_filter]
        split_ifs <;> omega
      have h2 := h a
      rw [h1, Multiset.card_add, ← Multiset.count_eq_card_filter_eq]
      push_cast
      omega
  exact key c (min_le_right _ _)
