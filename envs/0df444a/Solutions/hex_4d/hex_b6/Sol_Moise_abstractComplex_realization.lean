-- Prove2me | solution 1 for Moise.abstractComplex_realization
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-18T13:48:11.682753+00:00
-- url     : https://prove2.me/submissions/fa085059-5a52-44e2-a5eb-5d02b5e6b810

import Mathlib
import Definitions.hex_bd.hex_e7.Def_Moise_EuclideanComplex
import Definitions.hex_8a.hex_57.Def_Moise_AbstractComplex
set_option autoImplicit false
namespace Moise

noncomputable def curve (n : ℕ) (t : ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun k : Fin n => t ^ (k.val + 1))

lemma curve_apply (n : ℕ) (t : ℝ) (k : Fin n) : curve n t k = t ^ (k.val + 1) := rfl

lemma indep_curve {n : ℕ} (hn : 0 < n) (P : Finset (EuclideanSpace ℝ (Fin n)))
    (hP : ∀ p ∈ P, ∃ t : ℝ, p = curve n t) (hc : P.card ≤ n + 1) :
    AffineIndependent ℝ ((↑) : P → EuclideanSpace ℝ (Fin n)) := by
  classical
  rw [affineIndependent_iff_of_fintype]
  intro w hw hw0
  rw [Finset.weightedVSub_eq_linear_combination _ hw] at hw0
  let e := P.equivFin
  let f : P → ℝ := fun p => p.1 ⟨0, hn⟩
  have hfc : ∀ p : P, p.1 = curve n (f p) := by
    intro p
    obtain ⟨t, ht⟩ := hP p.1 p.2
    have : f p = t := by
      simp only [f]; rw [ht, curve_apply]; simp
    rw [this]; exact ht
  have hfinj : Function.Injective f := by
    intro p q h
    apply Subtype.ext
    rw [hfc p, hfc q, h]
  have key : ∀ i : Fin P.card, ∑ j : Fin P.card, (w (e.symm j)) * (f (e.symm j)) ^ (i : ℕ) = 0 := by
    intro i
    rw [Equiv.sum_comp e.symm (fun p => w p * f p ^ (i : ℕ))]
    by_cases h0 : (i : ℕ) = 0
    · rw [h0]; simpa using hw
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0
      have hkn : k < n := by have := i.2; omega
      have := congrArg (fun v : EuclideanSpace ℝ (Fin n) => v ⟨k, hkn⟩) hw0
      simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
      rw [hk]
      have h2 : ∀ p : P, w p * f p ^ k.succ = w p * (p.1).ofLp ⟨k, hkn⟩ := by
        intro p
        rw [hfc p]
        simp [curve_apply, curve]
      simp only [h2]
      simpa using this
  have hinj' : Function.Injective (fun j : Fin P.card => f (e.symm j)) :=
    hfinj.comp e.symm.injective
  have := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hinj' key
  intro i
  have := congrFun this (e i)
  simpa using this

lemma simplex_ext {n : ℕ} (σ τ : Simplex n) (h : σ.vertices = τ.vertices) : σ = τ := by
  cases σ; cases τ; simp only at h; subst h; rfl

lemma hull_coord {n : ℕ} (hn : 0 < n) (S : Finset (EuclideanSpace ℝ (Fin n)))
    (y : EuclideanSpace ℝ (Fin n)) (hy : y ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))) :
    ∃ z ∈ S, z ⟨0, hn⟩ ≤ y ⟨0, hn⟩ := by
  by_contra hcon
  push_neg at hcon
  have hconv : Convex ℝ {z : EuclideanSpace ℝ (Fin n) | y ⟨0, hn⟩ < z ⟨0, hn⟩} :=
    convex_halfSpace_gt (f := fun z : EuclideanSpace ℝ (Fin n) => z ⟨0, hn⟩)
      ⟨fun _ _ => rfl, fun _ _ => rfl⟩ _
  have := convexHull_min (s := (S : Set (EuclideanSpace ℝ (Fin n)))) (fun z hz => hcon z hz) hconv hy
  exact lt_irrefl _ (show y ⟨0, hn⟩ < y ⟨0, hn⟩ from this)

noncomputable def ιmap {V : Type*} (enc : V → ℕ) (n : ℕ) (v : V) : EuclideanSpace ℝ (Fin n) :=
  curve n ((enc v : ℝ) + 1)

lemma ιmap_inj {V : Type*} (enc : V → ℕ) (henc : Function.Injective enc) {n : ℕ} (hn : 0 < n) :
    Function.Injective (ιmap enc n) := by
  intro a b h
  have := congrArg (fun v : EuclideanSpace ℝ (Fin n) => v ⟨0, hn⟩) h
  simp only [ιmap, curve_apply] at this
  simp at this
  exact henc (by exact_mod_cast this)

lemma indep_image {V : Type*} (enc : V → ℕ) (d : ℕ) (s : Finset V) (hs : s.card ≤ d + 1) :
    AffineIndependent ℝ ((↑) : (s.image (ιmap enc (2 * d + 1))) → EuclideanSpace ℝ (Fin (2 * d + 1))) := by
  classical
  apply indep_curve (by omega)
  · intro p hp
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨_, rfl⟩
  · have := Finset.card_image_le (s := s) (f := ιmap enc (2 * d + 1))
    omega

lemma sub_mem {V : Type*} (enc : V → ℕ) (n : ℕ) (A : AbstractComplex V) (s : Finset V)
    (hs : s ∈ A.simplices) (Q : Finset (EuclideanSpace ℝ (Fin n)))
    (hQ : Q ⊆ s.image (ιmap enc n)) (hne : Q.Nonempty) :
    ∃ t ∈ A.simplices, t.image (ιmap enc n) = Q := by
  classical
  refine ⟨s.filter (fun v => ιmap enc n v ∈ Q), ?_, ?_⟩
  · apply A.face_closed hs _ (Finset.filter_subset _ _)
    obtain ⟨q, hq⟩ := hne
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (hQ hq)
    exact ⟨v, Finset.mem_filter.mpr ⟨hv, hq⟩⟩
  · ext q
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨v, ⟨_, hv⟩, rfl⟩; exact hv
    · intro hq
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (hQ hq)
      exact ⟨v, ⟨hv, hq⟩, rfl⟩


theorem main {V : Type*} [Countable V] (d : ℕ)
    (A : AbstractComplex V) (hdim : A.dimLe d) :
    ∃ K : EuclideanComplex (2 * d + 1), A.IsRealization K := by
  classical
  obtain ⟨enc, henc⟩ := Countable.exists_injective_nat V
  have hn : 0 < 2 * d + 1 := by omega
  set ι := ιmap enc (2 * d + 1) with hι
  have hιinj : Function.Injective ι := ιmap_inj enc henc hn
  let mk : ∀ s ∈ A.simplices, Simplex (2 * d + 1) := fun s hs =>
    { vertices := s.image ι
      nonempty := (A.nonempty s hs).image ι
      affineIndep := indep_image enc d s (hdim s hs) }
  let S : Set (Simplex (2 * d + 1)) := {σ | ∃ s ∈ A.simplices, σ.vertices = s.image ι}
  have hSmk : ∀ s (hs : s ∈ A.simplices), mk s hs ∈ S := fun s hs => ⟨s, hs, rfl⟩
  -- facts about S
  have hcard : ∀ σ ∈ S, σ.vertices.card ≤ d + 1 := by
    rintro σ ⟨s, hs, h⟩
    rw [h]; exact (Finset.card_image_le).trans (hdim s hs)
  have hpts : ∀ σ ∈ S, ∀ p ∈ σ.vertices, ∃ t : ℝ, p = curve (2 * d + 1) t := by
    rintro σ ⟨s, hs, h⟩ p hp
    rw [h] at hp
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨_, rfl⟩
  have hlf : LocallyFinite (fun σ : S => σ.1.carrier) := by
    intro x
    refine ⟨{y | y ⟨0, hn⟩ < x ⟨0, hn⟩ + 1}, ?_, ?_⟩
    · apply IsOpen.mem_nhds
      · exact isOpen_lt (by fun_prop) continuous_const
      · simp
    · set W : Set V := {v | enc v ≤ ⌈x ⟨0, hn⟩⌉₊} with hW
      have hWfin : W.Finite := Set.Finite.preimage henc.injOn (Set.finite_Iic _)
      have hF : (⋃ v ∈ W, {s ∈ A.simplices | v ∈ s}).Finite :=
        hWfin.biUnion (fun v _ => A.locallyFinite v)
      have himg : ((fun σ : S => σ.1.vertices) ''
          {σ : S | (σ.1.carrier ∩ {y | y ⟨0, hn⟩ < x ⟨0, hn⟩ + 1}).Nonempty}) ⊆
          (fun s : Finset V => s.image ι) '' (⋃ v ∈ W, {s ∈ A.simplices | v ∈ s}) := by
        rintro _ ⟨σ, ⟨y, hy1, hy2⟩, rfl⟩
        obtain ⟨z, hz, hzy⟩ := hull_coord hn σ.1.vertices y hy1
        obtain ⟨s, hs, hσ⟩ := σ.2
        have hz' := hz
        rw [hσ] at hz'
        obtain ⟨v, hvs, rfl⟩ := Finset.mem_image.mp hz'
        refine ⟨s, ?_, hσ.symm⟩
        simp only [Set.mem_iUnion]
        refine ⟨v, ?_, hs, hvs⟩
        have h1 : ι v ⟨0, hn⟩ = (enc v : ℝ) + 1 := by
          simp [hι, ιmap, curve_apply]
        have h2 : (enc v : ℝ) + 1 ≤ y ⟨0, hn⟩ := h1 ▸ hzy
        have h3 : (enc v : ℝ) < x ⟨0, hn⟩ := by
          have : y ⟨0, hn⟩ < x ⟨0, hn⟩ + 1 := hy2
          linarith
        show enc v ≤ ⌈x ⟨0, hn⟩⌉₊
        exact (Nat.cast_le (α := ℝ)).mp ((le_of_lt h3).trans (Nat.le_ceil _))
      refine Set.Finite.of_finite_image ((hF.image _).subset himg) ?_
      intro σ _ τ _ h
      exact Subtype.ext (simplex_ext _ _ h)
  have hface : ∀ {σ τ : Simplex (2 * d + 1)}, σ ∈ S → τ.IsFace σ → τ ∈ S := by
    rintro σ τ ⟨s, hs, h⟩ hτ
    have hτ' : τ.vertices ⊆ s.image ι := h ▸ hτ
    obtain ⟨t, ht, hti⟩ := sub_mem enc (2 * d + 1) A s hs τ.vertices hτ' τ.nonempty
    exact ⟨t, ht, hti.symm⟩
  have hinter : ∀ {σ₁ σ₂ : Simplex (2 * d + 1)}, σ₁ ∈ S → σ₂ ∈ S →
      (σ₁.carrier ∩ σ₂.carrier).Nonempty →
      ∃ τ ∈ S, τ.IsFace σ₁ ∧ τ.IsFace σ₂ ∧ τ.carrier = σ₁.carrier ∩ σ₂.carrier := by
    intro σ₁ σ₂ h₁ h₂ hne
    have hu : AffineIndependent ℝ ((↑) : (σ₁.vertices ∪ σ₂.vertices : Finset _) → EuclideanSpace ℝ (Fin (2 * d + 1))) := by
      apply indep_curve hn
      · intro p hp
        rcases Finset.mem_union.mp hp with hp | hp
        · exact hpts σ₁ h₁ p hp
        · exact hpts σ₂ h₂ p hp
      · have := Finset.card_union_le σ₁.vertices σ₂.vertices
        have := hcard σ₁ h₁
        have := hcard σ₂ h₂
        omega
    have hI := hu.convexHull_inter (t₁ := σ₁.vertices) (t₂ := σ₂.vertices)
      Finset.subset_union_left Finset.subset_union_right
    have hI' : convexHull ℝ ((σ₁.vertices ∩ σ₂.vertices : Finset _) : Set (EuclideanSpace ℝ (Fin (2 * d + 1)))) =
        σ₁.carrier ∩ σ₂.carrier := by
      rw [Finset.coe_inter]; exact hI
    have hne' : (σ₁.vertices ∩ σ₂.vertices).Nonempty := by
      by_contra hcon
      rw [Finset.not_nonempty_iff_eq_empty] at hcon
      rw [hcon] at hI'
      simp at hI'
      rw [← hI'] at hne
      simp at hne
    obtain ⟨s, hs, hsi⟩ := h₁
    obtain ⟨t, ht, hti⟩ := sub_mem enc (2 * d + 1) A s hs (σ₁.vertices ∩ σ₂.vertices)
      (hsi ▸ Finset.inter_subset_left) hne'
    refine ⟨mk t ht, hSmk t ht, ?_, ?_, ?_⟩
    · show t.image ι ⊆ σ₁.vertices
      rw [hti]; exact Finset.inter_subset_left
    · show t.image ι ⊆ σ₂.vertices
      rw [hti]; exact Finset.inter_subset_right
    · show convexHull ℝ ((t.image ι : Finset _) : Set (EuclideanSpace ℝ (Fin (2 * d + 1)))) = _
      rw [hti]; exact hI'
  refine ⟨⟨S, hlf, hface, hinter⟩, ι, hιinj, rfl, ?_⟩
  intro s hs
  exact ⟨mk s hs, hSmk s hs, rfl⟩

end Moise

theorem solution {V : Type*} [Countable V] (d : ℕ)
    (A : Moise.AbstractComplex V) (hdim : A.dimLe d) :
    ∃ K : Moise.EuclideanComplex (2 * d + 1), A.IsRealization K :=
  Moise.main d A hdim
