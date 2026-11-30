-- Prove2me | solution 1 for GlobalTheory.GenericFreeness.HasBasisAway.iSup
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T18:43:36.725139+00:00
-- url     : https://prove2.me/submissions/ad0f1877-0e62-420a-9e14-26e5611999df

import Definitions.hex_8c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPowSmulMemRangeOfSurjectiveBaseChange
import Mathlib
import Mathlib.Tactic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Submodule TensorProduct
open GlobalTheory
open GlobalTheory.GenericFreeness

namespace GF
universe u v
open GlobalTheory.GenericFreeness
variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

lemma mono {a b : R} {P Q : Submodule R M} (h : HasBasisAway a P Q) : HasBasisAway (a * b) P Q := by
  obtain ⟨s, h1, h2, h3⟩ := h
  refine ⟨s, h1, h2, fun m hm => ?_⟩
  obtain ⟨n, hn⟩ := h3 m hm
  refine ⟨n, ?_⟩
  rw [mul_pow, mul_comm, mul_smul]
  exact Submodule.smul_mem _ _ hn

lemma trans {a : R} {P Q Q' : Submodule R M} (hPQ : P ≤ Q) (hQ : Q ≤ Q') {s t : Set M}
    (hs : IsBasisAway a P Q s) (ht : IsBasisAway a Q Q' t) : IsBasisAway a P Q' (s ∪ t) := by
  obtain ⟨s1, s2, s3⟩ := hs
  obtain ⟨t1, t2, t3⟩ := ht
  refine ⟨Set.union_subset (s1.trans hQ) t1, ?_, fun m hm => ?_⟩
  · have key : LinearIndepOn R (Submodule.factor hPQ ∘ P.mkQ) t := by
      have : Submodule.factor hPQ ∘ P.mkQ = Q.mkQ := by funext x; rfl
      rw [this]; exact t2
    refine LinearIndepOn.union_of_quotient s2 ?_
    have hle : Submodule.span R (P.mkQ '' s) ≤ Submodule.map P.mkQ Q := by
      rw [Submodule.span_le]; rintro _ ⟨x, hx, rfl⟩; exact ⟨x, s1 hx, rfl⟩
    have g : ∃ g : ((M ⧸ P) ⧸ Submodule.span R (P.mkQ '' s)) →ₗ[R] M ⧸ Q, ∀ x : M, g (Submodule.Quotient.mk (P.mkQ x)) = Q.mkQ x := by
      refine ⟨Submodule.liftQ _ (Submodule.factor hPQ) ?_, fun x => rfl⟩
      refine hle.trans ?_
      rintro _ ⟨x, hx, rfl⟩
      rw [LinearMap.mem_ker]
      exact (Submodule.Quotient.mk_eq_zero Q).mpr hx
    obtain ⟨g, hg⟩ := g
    refine LinearIndependent.of_comp g ?_
    have e : (g ∘ ((Submodule.span R (P.mkQ '' s)).mkQ ∘ P.mkQ) ∘ ((↑) : t → M)) = Q.mkQ ∘ ((↑) : t → M) := by
      funext x; exact hg _
    show LinearIndependent R (g ∘ ((Submodule.span R (P.mkQ '' s)).mkQ ∘ P.mkQ) ∘ ((↑) : t → M))
    rw [e]; exact t2
  · obtain ⟨n, hn⟩ := t3 m hm
    obtain ⟨q, hq, y, hy, e⟩ := Submodule.mem_sup.1 hn
    obtain ⟨k, hk⟩ := s3 q hq
    refine ⟨k + n, ?_⟩
    rw [pow_add, mul_smul, ← e, smul_add]
    refine add_mem ?_ ?_
    · exact SetLike.le_def.mp (sup_le_sup_left (Submodule.span_mono (R := R) (M := M) (Set.subset_union_left (s := s) (t := t))) P) hk
    · exact Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.span_mono Set.subset_union_right hy))

lemma trans' {a : R} {P Q Q' : Submodule R M} (hPQ : P ≤ Q) (hQ : Q ≤ Q')
    (hs : HasBasisAway a P Q) (ht : HasBasisAway a Q Q') : HasBasisAway a P Q' := by
  obtain ⟨s, hs⟩ := hs
  obtain ⟨t, ht⟩ := ht
  exact ⟨_, trans hPQ hQ hs ht⟩

lemma isup {a : R} (F : ℕ → Submodule R M) (hF : Monotone F)
    (h : ∀ d, HasBasisAway a (F d) (F (d + 1))) : HasBasisAway a (F 0) (⨆ d, F d) := by
  classical
  choose t ht using h
  let S : ℕ → Set M := fun d => Nat.rec ∅ (fun i Si => Si ∪ t i) d
  have hS : ∀ d, IsBasisAway a (F 0) (F d) (S d) := by
    intro d
    induction d with
    | zero =>
      refine ⟨Set.empty_subset _, linearIndepOn_empty _ _, fun m hm => ⟨0, ?_⟩⟩
      simpa using Submodule.mem_sup_left hm
    | succ d ih => exact trans (hF (Nat.zero_le d)) (hF (Nat.le_succ d)) ih (ht d)
  have hm : Monotone S := monotone_nat_of_le_succ fun d => Set.subset_union_left
  refine ⟨⋃ d, S d, ?_, ?_, fun m hmm => ?_⟩
  · exact Set.iUnion_subset fun d => (hS d).1.trans (le_iSup F d)
  · exact linearIndepOn_iUnion_of_directed hm.directed_le fun d => (hS d).2.1
  · obtain ⟨d, hd⟩ := (Submodule.mem_iSup_of_directed F hF.directed_le).1 hmm
    obtain ⟨n, hn⟩ := (hS d).2.2 m hd
    exact ⟨n, SetLike.le_def.mp (sup_le_sup_left (Submodule.span_mono (Set.subset_iUnion S d)) (F 0)) hn⟩

end GF
variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
  {X : Type*} [AddCommGroup X] [Module R X]
theorem _root_.solution {a : R} (F : ℕ → Submodule R M) (hF : Monotone F)
    (h : ∀ d, HasBasisAway a (F d) (F (d + 1))) : HasBasisAway a (F 0) (⨆ d, F d)  := by
  exact GF.isup F hF h
