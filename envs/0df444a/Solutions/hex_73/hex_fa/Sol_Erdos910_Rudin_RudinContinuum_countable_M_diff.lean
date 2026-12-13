-- Prove2me | solution 1 for Erdos910.Rudin.RudinContinuum.countable_M_diff
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:36:09.014903+00:00
-- url     : https://prove2.me/submissions/3767209d-de99-418b-ac38-6041f462ea2c

import Mathlib
import Definitions.hex_1d.hex_9a.Def_Rudin_Construction
import Theorems.hex_a5.hex_4b.Thm_Erdos910_Rudin_inter_separator_nonempty_of_isPreconnected
import Theorems.hex_ec.hex_7e.Thm_Erdos910_Rudin_IsIndecomposable_union_ne
import Theorems.hex_49.hex_72.Thm_Erdos910_Rudin_closure_eq_of_countable_inter_composant
import Theorems.hex_13.hex_78.Thm_Erdos910_Rudin_RudinContinuum_exists_good
import Theorems.hex_fb.hex_16.Thm_Erdos910_Rudin_exists_countable_condensation
import Theorems.hex_d4.hex_bc.Thm_Erdos910_Rudin_RudinContinuum_stage_inv

section
open Set Metric Topology

namespace Erdos910.Rudin

variable {E : Type*} [MetricSpace E]

variable {K : Set E} {p q : E}

theorem composant_subset : composant K p ⊆ K := by
  rintro x ⟨C, ⟨-, -, hCK, -⟩, hx⟩
  exact hCK hx

theorem subset_composant {C : Set E} (hC : IsContinuum C) (hpC : p ∈ C) (hCK : C ⊆ K)
    (hne : C ≠ K) : C ⊆ composant K p :=
  fun _ hx => ⟨C, ⟨hC, hpC, hCK, hne⟩, hx⟩

theorem mem_composant_self (hK : K.Nontrivial) (hp : p ∈ K) : p ∈ composant K p := by
  refine subset_composant ⟨isCompact_singleton, isConnected_singleton⟩ rfl
    (singleton_subset_iff.2 hp) ?_ rfl
  rintro rfl
  exact hK.not_subsingleton subsingleton_singleton

theorem IsIndecomposable.composant_subset_of_inter (hK : IsIndecomposable K)
    (h : (composant K p ∩ composant K q).Nonempty) : composant K p ⊆ composant K q := by
  obtain ⟨x, ⟨A, ⟨hA, hpA, hAK, hAne⟩, hxA⟩, ⟨B, ⟨hB, hqB, hBK, hBne⟩, hxB⟩⟩ := h
  rintro y ⟨C, ⟨hC, hpC, hCK, hCne⟩, hyC⟩
  obtain ⟨hCA, hCAne⟩ := hK.union_ne hC hA hCne hAne ⟨p, hpC, hpA⟩
  obtain ⟨hCAB, hCABne⟩ := hK.union_ne hCA hB hCAne hBne ⟨x, Or.inr hxA, hxB⟩
  exact subset_composant hCAB (Or.inr hqB) (union_subset (union_subset hCK hAK) hBK) hCABne
    (Or.inl (Or.inl hyC))

/-- In an indecomposable continuum, two composants are equal or disjoint. -/
theorem IsIndecomposable.composant_eq_of_inter (hK : IsIndecomposable K)
    (h : (composant K p ∩ composant K q).Nonempty) : composant K p = composant K q :=
  (hK.composant_subset_of_inter h).antisymm
    (hK.composant_subset_of_inter (by rwa [inter_comm]))

end Erdos910.Rudin
end

section
open Set Metric Topology

namespace Erdos910.Rudin

variable {E : Type} [MetricSpace E]

section Comp

variable {K : Set E}

theorem composant_eq_of_mem (hK : IsIndecomposable K) (hnt : K.Nontrivial) {p q : E}
    (h : q ∈ composant K p) : composant K q = composant K p :=
  hK.composant_eq_of_inter ⟨q, mem_composant_self hnt (composant_subset h), h⟩

end Comp

namespace RudinContinuum

variable (R : RudinContinuum E)

variable {R}

end RudinContinuum

end Erdos910.Rudin
end

section
open Set Metric Topology Cardinal Ordinal Order

namespace Erdos910.Rudin

section Card

variable {X : Type} [MetricSpace X] [TopologicalSpace.SeparableSpace X]

end Card

namespace RudinContinuum

variable {E : Type} [MetricSpace E] (R : RudinContinuum E)

theorem add_one_lt_omega1 {α : Ordinal.{0}} (h : α < ω₁) : α + 1 < ω₁ := by
  rw [← Order.succ_eq_add_one]
  rw [← ord_aleph] at h ⊢
  exact (isSuccLimit_ord aleph0_lt_aleph_one.le).succ_lt h

variable {R}

theorem step_spec {s : St E} (hs : R.Inv s) (t : R.Tgt) :
    R.Inv (step t s) ∧ Mono s (step t s) ∧ R.Handled t s (step t s) := by
  rw [step, dif_pos (exists_good hs t)]
  exact Classical.choose_spec (exists_good hs t)

variable (R)

variable {R} (g : Ordinal.{0} → R.Tgt)

theorem stage_add_one (α : Ordinal.{0}) : R.stage g (α + 1) = step (g α) (R.stage g α) := by
  simp [stage]

variable (R)

variable {R}

theorem M_subset : R.M g ⊆ R.I :=
  iUnion₂_subset fun α h => (stage_inv g α h).1.sub

theorem M_disjoint_Z {α : Ordinal.{0}} (hα : α < ω₁) : Disjoint (R.M g) (R.stage g α).Z := by
  rw [disjoint_left]
  intro x hx hxZ
  obtain ⟨γ, hγ, hxγ⟩ := mem_iUnion₂.1 hx
  have hμ : max γ α < ω₁ := max_lt hγ hα
  have := stage_inv g _ hμ
  exact disjoint_left.1 this.1.h1 ((this.2 γ (le_max_left _ _)).A hxγ)
    ((this.2 α (le_max_right _ _)).Z hxZ)

theorem M_eq_of_mem_composant {p q : E} (hp : p ∈ R.M g) (hq : q ∈ R.M g)
    (hqp : q ∈ composant R.I p) : q = p := by
  obtain ⟨γ, hγ, hpγ⟩ := mem_iUnion₂.1 hp
  obtain ⟨δ, hδ, hqδ⟩ := mem_iUnion₂.1 hq
  have hμ : max γ δ < ω₁ := max_lt hγ hδ
  have hinv := stage_inv g _ hμ
  have hp' := (hinv.2 γ (le_max_left _ _)).A hpγ
  have hq' := (hinv.2 δ (le_max_right _ _)).A hqδ
  by_contra hne
  exact disjoint_left.1 hinv.1.h1 hq' (hinv.1.h2 p hp' ⟨hqp, hne⟩)

theorem M_countable_inter_composant (p : E) : (R.M g ∩ composant R.I p).Countable := by
  refine Set.Subsingleton.countable fun x hx y hy => ?_
  have hyx : y ∈ composant R.I x := by
    rw [composant_eq_of_mem R.indec R.nontrivial hx.2]; exact hy.2
  exact (M_eq_of_mem_composant g hx.1 hy.1 hyx).symm

variable {g}

end RudinContinuum

end Erdos910.Rudin
end

open Set Metric Topology Cardinal Ordinal Order
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.RudinContinuum
variable {E : Type} [MetricSpace E] (R : RudinContinuum E)
variable {R}
variable (R)
variable {R} (g : Ordinal.{0} → R.Tgt)
variable (R)
variable {R}
variable {g}
theorem solution [TopologicalSpace.SeparableSpace E]
    (hg : ∀ t, ∃ α < ω₁, g α = t) {N : Set E} (hNM : N ⊆ R.M g) (hN : IsConnected N)
    (hNt : N.Nontrivial) : (R.M g \ N).Countable := by
  by_contra hunc
  set Y := R.M g \ N
  obtain ⟨C, hCY, hCc, hcond⟩ := exists_countable_condensation Y
  set P := Y \ C
  have hPne : P.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at h
    exact hunc (hCc.mono h)
  obtain ⟨B, hBP, hBc, hPB⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace P).exists_countable_dense_subset
  have hBM : B ⊆ R.M g := hBP.trans (sdiff_subset.trans sdiff_subset)
  have hB𝔅 : B ∈ R.frakB :=
    ⟨hBc, hBM.trans (M_subset g), fun p hp q hq hqp => M_eq_of_mem_composant g (hBM hp) (hBM hq) hqp⟩
  have hBne : B.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    obtain ⟨x, hx⟩ := hPne
    have := hPB hx
    rw [h, closure_empty] at this
    exact this
  obtain ⟨α, hα, hgα⟩ := hg (Sum.inl ⟨B, hB𝔅⟩)
  have hBZ : B \ (R.stage g α).Z = B :=
    sdiff_eq_left.2 ((M_disjoint_Z g hα).mono_left hBM)
  have hα1 := add_one_lt_omega1 hα
  have hMZ := M_disjoint_Z g hα1
  have h := (step_spec (stage_inv g α hα).1 (g α)).2.2
  have hst : R.stage g (α + 1) = step (Sum.inl ⟨B, hB𝔅⟩) (R.stage g α) := by
    rw [stage_add_one, hgα]
  rw [hgα] at h
  simp only [Handled, hBZ] at h
  rw [← hst] at h
  rcases h hBne with ⟨T, hT, hTZ⟩ | ⟨W, hWB, hWZ⟩
  · -- Case 2(i): `N` misses the separating set `T`, but is dense in `I`
    have hdense := closure_eq_of_countable_inter_composant R.indec.1 (M_subset g)
      (M_countable_inter_composant g) hNM hN.isPreconnected hNt
    obtain ⟨x, hxN, hxT⟩ := inter_separator_nonempty_of_isPreconnected hN.isPreconnected
      (hNM.trans (M_subset g)) hdense.symm.subset hT
    have hxB : x ∉ B := fun h => (hBP h).1.2 hxN
    exact disjoint_left.1 hMZ (hNM hxN) (hTZ ⟨hxT, hxB⟩)
  · -- Case 2(ii): `W ∩ closure B` contains a point of `M` outside `A_α`
    obtain ⟨b, hbW, hbB⟩ := hWB
    obtain ⟨O, hO, hWO⟩ := R.sec_open W
    rw [hWO] at hbW hWZ
    have hbP := hBP hbB
    have hOY : ¬ (O ∩ Y).Countable := hcond b hbP O hO hbW.2
    have hsub : ¬ O ∩ Y ⊆ C ∪ (R.stage g α).A := fun h =>
      hOY ((hCc.union (stage_inv g α hα).1.h3).mono h)
    obtain ⟨x, ⟨hxO, hxY⟩, hx⟩ := not_subset.1 hsub
    have hxP : x ∈ P := ⟨hxY, fun h => hx (Or.inl h)⟩
    have hxW : x ∈ (R.I ∩ O) ∩ closure B :=
      ⟨⟨M_subset g hxY.1, hxO⟩, hPB hxP⟩
    exact disjoint_left.1 hMZ hxY.1 (hWZ ⟨hxW, fun h => hx (Or.inr h)⟩)
