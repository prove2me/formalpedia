-- Prove2me | solution 1 for two_components_structure
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:35:06.315466+00:00
-- url     : https://prove2.me/submissions/d143a8c2-51cc-4245-8e16-aabc5c6e3de5

import Mathlib
import Definitions.hex_56.hex_69.Def_OneMfld_Outer
import Definitions.hex_7b.hex_f0.Def_OneMfld_TransitionMono
import Definitions.hex_aa.hex_7f.Def_OneMfld_GlueCore
import Definitions.hex_b8.hex_c8.Def_OneMfld_TwoComponents
import Theorems.hex_e2.hex_c8.Thm_overlap_component_outer_Ioo


set_option autoImplicit true
open Set Filter Topology
variable {M : Type*} [TopologicalSpace M]
theorem _root_.solution [T2Space M] (a b : OpenPartialHomeomorph M NNReal)
    (hat : a.target = Ioo 0 1)
    (hb : IsConnected b.source)
    (_hab : (a.source \ b.source).Nonempty)
    (hba : (b.source \ a.source).Nonempty)
    (hne : (a.source ∩ b.source).Nonempty)
    (hdisc : ¬ IsConnected (a.source ∩ b.source)) :
    ∃ (W₀ W₁ : Set M) (r p : NNReal),
      a.source ∩ b.source = W₀ ∪ W₁ ∧
      (∀ z ∈ W₀, connectedComponentIn (a.source ∩ b.source) z = W₀) ∧
      (∀ z ∈ W₁, connectedComponentIn (a.source ∩ b.source) z = W₁) ∧
      Disjoint W₀ W₁ ∧
      a '' W₀ = Ioo 0 r ∧ a '' W₁ = Ioo p 1 ∧
      0 < r ∧ r ≤ p ∧ p < 1 := by
  set S := a.source ∩ b.source with hSdef
  have hSa : S ⊆ a.source := inter_subset_left
  have outer : ∀ x ∈ S,
      (∃ p, 0 ≤ p ∧ p < 1 ∧ a '' connectedComponentIn S x = Ioo p 1) ∨
      (∃ q, 0 < q ∧ q ≤ 1 ∧ a '' connectedComponentIn S x = Ioo 0 q) :=
    fun x hx => overlap_component_outer_Ioo a b hat hb hba hx
  -- Two components whose images are both lower end-segments coincide.
  have hlow : ∀ x y : M, ∀ r r' : NNReal, 0 < r → 0 < r' →
      a '' connectedComponentIn S x = Ioo 0 r →
      a '' connectedComponentIn S y = Ioo 0 r' →
      connectedComponentIn S x = connectedComponentIn S y := by
    intro x y r r' hr hr' hix hiy
    obtain ⟨z, hz1, hz2⟩ := exists_between (lt_min hr hr')
    have hzx : z ∈ a '' connectedComponentIn S x :=
      hix ▸ mem_Ioo.mpr ⟨hz1, hz2.trans_le (min_le_left _ _)⟩
    have hzy : z ∈ a '' connectedComponentIn S y :=
      hiy ▸ mem_Ioo.mpr ⟨hz1, hz2.trans_le (min_le_right _ _)⟩
    obtain ⟨w1, hw1, hw1z⟩ := hzx
    obtain ⟨w2, hw2, hw2z⟩ := hzy
    have hw12 : w1 = w2 :=
      a.injOn (hSa (connectedComponentIn_subset _ _ hw1))
        (hSa (connectedComponentIn_subset _ _ hw2)) (hw1z.trans hw2z.symm)
    calc connectedComponentIn S x
        = connectedComponentIn S w1 := connectedComponentIn_eq hw1
      _ = connectedComponentIn S w2 := by rw [hw12]
      _ = connectedComponentIn S y := (connectedComponentIn_eq hw2).symm
  -- Two components whose images are both upper end-segments coincide.
  have hup : ∀ x y : M, ∀ p p' : NNReal, p < 1 → p' < 1 →
      a '' connectedComponentIn S x = Ioo p 1 →
      a '' connectedComponentIn S y = Ioo p' 1 →
      connectedComponentIn S x = connectedComponentIn S y := by
    intro x y p p' hp hp' hix hiy
    obtain ⟨z, hz1, hz2⟩ := exists_between (max_lt hp hp')
    have hzx : z ∈ a '' connectedComponentIn S x :=
      hix ▸ mem_Ioo.mpr ⟨(le_max_left _ _).trans_lt hz1, hz2⟩
    have hzy : z ∈ a '' connectedComponentIn S y :=
      hiy ▸ mem_Ioo.mpr ⟨(le_max_right _ _).trans_lt hz1, hz2⟩
    obtain ⟨w1, hw1, hw1z⟩ := hzx
    obtain ⟨w2, hw2, hw2z⟩ := hzy
    have hw12 : w1 = w2 :=
      a.injOn (hSa (connectedComponentIn_subset _ _ hw1))
        (hSa (connectedComponentIn_subset _ _ hw2)) (hw1z.trans hw2z.symm)
    calc connectedComponentIn S x
        = connectedComponentIn S w1 := connectedComponentIn_eq hw1
      _ = connectedComponentIn S w2 := by rw [hw12]
      _ = connectedComponentIn S y := (connectedComponentIn_eq hw2).symm
  -- Main construction from one lower-imaged and one upper-imaged (distinct) component.
  have main : ∀ x' y' : M, ∀ r p : NNReal, 0 < r → p < 1 →
      a '' connectedComponentIn S x' = Ioo 0 r →
      a '' connectedComponentIn S y' = Ioo p 1 →
      connectedComponentIn S x' ≠ connectedComponentIn S y' →
      ∃ (W₀ W₁ : Set M) (r' p' : NNReal),
        S = W₀ ∪ W₁ ∧
        (∀ z ∈ W₀, connectedComponentIn S z = W₀) ∧
        (∀ z ∈ W₁, connectedComponentIn S z = W₁) ∧
        Disjoint W₀ W₁ ∧
        a '' W₀ = Ioo 0 r' ∧ a '' W₁ = Ioo p' 1 ∧
        0 < r' ∧ r' ≤ p' ∧ p' < 1 := by
    intro x' y' r p hr0 hp1 hxi hyi hne'
    have hcomp₀ : ∀ z ∈ connectedComponentIn S x',
        connectedComponentIn S z = connectedComponentIn S x' :=
      fun z hz => (connectedComponentIn_eq hz).symm
    have hcomp₁ : ∀ z ∈ connectedComponentIn S y',
        connectedComponentIn S z = connectedComponentIn S y' :=
      fun z hz => (connectedComponentIn_eq hz).symm
    have hdisj : Disjoint (connectedComponentIn S x') (connectedComponentIn S y') := by
      rw [Set.disjoint_left]
      intro z hz₀ hz₁
      exact hne' ((hcomp₀ z hz₀).symm.trans (hcomp₁ z hz₁))
    have hunion : S = connectedComponentIn S x' ∪ connectedComponentIn S y' := by
      apply subset_antisymm
      · intro z hz
        rcases outer z hz with ⟨p'', _, hp''1, hpi''⟩ | ⟨r'', hr''0, _, hri''⟩
        · right
          rw [← hup z y' p'' p hp''1 hp1 hpi'' hyi]
          exact mem_connectedComponentIn hz
        · left
          rw [← hlow z x' r'' r hr''0 hr0 hri'' hxi]
          exact mem_connectedComponentIn hz
      · exact union_subset (connectedComponentIn_subset _ _)
          (connectedComponentIn_subset _ _)
    have hrp : r ≤ p := by
      by_contra h
      rw [not_le] at h
      obtain ⟨t, ht1, ht2⟩ := exists_between (lt_min h hp1)
      have htW₀ : t ∈ a '' connectedComponentIn S x' :=
        hxi ▸ mem_Ioo.mpr ⟨(zero_le : (0 : NNReal) ≤ p).trans_lt ht1,
          ht2.trans_le (min_le_left _ _)⟩
      have htW₁ : t ∈ a '' connectedComponentIn S y' :=
        hyi ▸ mem_Ioo.mpr ⟨ht1, ht2.trans_le (min_le_right _ _)⟩
      obtain ⟨w1, hw1, hw1t⟩ := htW₀
      obtain ⟨w2, hw2, hw2t⟩ := htW₁
      have hw12 : w1 = w2 :=
        a.injOn (hSa (connectedComponentIn_subset _ _ hw1))
          (hSa (connectedComponentIn_subset _ _ hw2)) (hw1t.trans hw2t.symm)
      have hw2' : w1 ∈ connectedComponentIn S y' := by rw [hw12]; exact hw2
      exact Set.disjoint_left.mp hdisj hw1 hw2'
    exact ⟨connectedComponentIn S x', connectedComponentIn S y', r, p,
      hunion, hcomp₀, hcomp₁, hdisj, hxi, hyi, hr0, hrp, hp1⟩
  -- Produce two distinct components.
  obtain ⟨x₀, hx₀⟩ := hne
  have hSnW : ¬ (S ⊆ connectedComponentIn S x₀) := by
    intro h
    apply hdisc
    have hSW : S = connectedComponentIn S x₀ :=
      subset_antisymm h (connectedComponentIn_subset S x₀)
    rw [hSW]
    exact isConnected_connectedComponentIn_iff.mpr hx₀
  obtain ⟨y₀, hy₀S, hy₀W⟩ := not_subset.mp hSnW
  have hWW' : connectedComponentIn S x₀ ≠ connectedComponentIn S y₀ := by
    intro h
    apply hy₀W
    rw [h]
    exact mem_connectedComponentIn hy₀S
  rcases outer x₀ hx₀ with ⟨p, _, hp1, hpi⟩ | ⟨r, hr0, _, hri⟩ <;>
    rcases outer y₀ hy₀S with ⟨p', _, hp'1, hpi'⟩ | ⟨r', hr'0, _, hri'⟩
  · exact absurd (hup x₀ y₀ p p' hp1 hp'1 hpi hpi') hWW'
  · exact main y₀ x₀ r' p hr'0 hp1 hri' hpi (Ne.symm hWW')
  · exact main x₀ y₀ r p' hr0 hp'1 hri hpi' hWW'
  · exact absurd (hlow x₀ y₀ r r' hr0 hr'0 hri hri') hWW'
