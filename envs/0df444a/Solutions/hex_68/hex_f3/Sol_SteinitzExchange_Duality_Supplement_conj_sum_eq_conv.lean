-- Prove2me | solution 1 for SteinitzExchange.Duality.Supplement.conj_sum_eq_conv
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:23:47.539376+00:00
-- url     : https://prove2.me/submissions/db799f83-4be5-49a8-b558-cb3f8b5b9572

import Mathlib
import Definitions.hex_07.hex_19.Def_SteinitzExchange_Duality_IntegralBaseSet
import Definitions.hex_66.hex_ca.Def_SteinitzExchange_Duality_Exchange
import Definitions.hex_c8.hex_dd.Def_SteinitzExchange_Duality_Conjugate
import Definitions.hex_97.hex_80.Def_SteinitzExchange_Duality_Supplement_ConjugateConvolution

open SteinitzExchange
open SteinitzExchange.Duality
open SteinitzExchange.Duality.Supplement

/-- Murota 1996, p. 303, Theorem 6.11. Let `B₁, B₂ ⊆ ℤ^V` be finite integral base sets. If
`ω₁ : B₁ → ℝ` and `ω₂ : B₂ → ℝ` satisfy (EXC) and `B₁ ∩ B₂ ≠ ∅`, then the concave conjugate of
`ω₁ + ω₂ : B₁ ∩ B₂ → ℝ` equals `ω₁° □_ℝ ω₂°` on `ℝ^V` (Eq. (6.18)). If, in addition, `ω₁` and
`ω₂` are integer-valued, then `(ω₁ + ω₂)° = ω₁° □_ℤ ω₂°` on `ℤ^V` (Eq. (6.19)). -/
theorem solution {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (B₁ B₂ : Finset (V → ℤ)) (hB₁ : IsIntegralBaseSet B₁) (hB₂ : IsIntegralBaseSet B₂)
    (ω₁ ω₂ : (V → ℤ) → ℝ) (hω₁ : SatisfiesEXC B₁ ω₁) (hω₂ : SatisfiesEXC B₂ ω₂)
    (hne : (B₁ ∩ B₂).Nonempty) :
    (∀ p : V → ℝ,
      ((concaveConj (B₁ ∩ B₂) (fun x => ω₁ x + ω₂ x) p : ℝ) : EReal) =
        realConjConv B₁ ω₁ B₂ ω₂ p) ∧
    ((∀ x ∈ B₁, ∃ k : ℤ, ω₁ x = k) → (∀ x ∈ B₂, ∃ k : ℤ, ω₂ x = k) →
      ∀ p : V → ℤ,
        ((concaveConj (B₁ ∩ B₂) (fun x => ω₁ x + ω₂ x) (toReal p) : ℝ) : EReal) =
          intConjConv B₁ ω₁ B₂ ω₂ p) := by
            have DS : ∀ (ω ζ : (V → ℤ) → ℝ), SatisfiesEXC B₁ ω → SatisfiesEXC B₂ (fun x => -ζ x) →
                (∀ p : V → ℝ, concaveConj B₁ ω p ≤ convexConj B₂ ζ p) →
                (∃ β : ℝ, ∃ xs ∈ B₁ ∩ B₂, ∀ p : V → ℝ,
                  concaveConj B₁ ω p ≤ β + pairing p (toReal xs) ∧
                    β + pairing p (toReal xs) ≤ convexConj B₂ ζ p) ∧
                ((∀ x ∈ B₁, ∃ k : ℤ, ω x = k) → (∀ x ∈ B₂, ∃ k : ℤ, ζ x = k) →
                  ∃ β : ℤ, ∃ xs ∈ B₁ ∩ B₂, ∀ p : V → ℝ,
                    concaveConj B₁ ω p ≤ (β : ℝ) + pairing p (toReal xs) ∧
                      (β : ℝ) + pairing p (toReal xs) ≤ convexConj B₂ ζ p) := by
              intro ω ζ hω hζ hle
              clear hω₁ hω₂ hne
              clear ω₁ ω₂
              classical
              -- evaluation of chi
              have chi_self : ∀ u : V, (chi u : V → ℤ) u = 1 := fun u => by simp [chi]
              have chi_ne : ∀ u v : V, v ≠ u → (chi u : V → ℤ) v = 0 := fun u v h => by
                simp [chi, Pi.single_apply, h]
              have chi_nn : ∀ u v : V, 0 ≤ (chi u : V → ℤ) v := fun u v => by
                by_cases h : v = u
                · rw [h, chi_self]; norm_num
                · rw [chi_ne u v h]
              have chi_sum : ∀ (u : V) (T : Finset V), u ∈ T → ∑ v ∈ T, (chi u : V → ℤ) v = 1 := by
                intro u T hu
                simp only [chi, Pi.single_apply]
                rw [Finset.sum_ite_eq' T u]; simp [hu]
              -- the l1 distance
              let N : (V → ℤ) → ℕ := fun a => ∑ v, (a v).natAbs
              have hN : ∀ (a b : V → ℤ) (u v : V), b u < a u → a v < b v →
                  N (a - chi u + chi v - b) < N (a - b) := by
                intro a b u v hu hv
                have huv : u ≠ v := by rintro rfl; omega
                refine Finset.sum_lt_sum ?_ ⟨u, Finset.mem_univ _, ?_⟩
                · intro i _
                  simp only [Pi.sub_apply, Pi.add_apply]
                  by_cases h1 : i = u
                  · subst h1; rw [chi_self, chi_ne v i huv]; omega
                  · rw [chi_ne u i h1]
                    by_cases h2 : i = v
                    · subst h2; rw [chi_self]; omega
                    · rw [chi_ne v i h2]; omega
                · simp only [Pi.sub_apply, Pi.add_apply]
                  rw [chi_self, chi_ne v u huv]; omega
              -- sums of exchange sets
              have hsum : ∀ A₁ A₂ : Set (V → ℤ),
                  (∀ x ∈ A₁, ∀ y ∈ A₁, ∀ u, y u < x u → ∃ v, x v < y v ∧ x - chi u + chi v ∈ A₁) →
                  (∀ x ∈ A₂, ∀ y ∈ A₂, ∀ u, y u < x u → ∃ v, x v < y v ∧ x - chi u + chi v ∈ A₂) →
                  ∀ x, (∃ x₁ ∈ A₁, ∃ x₂ ∈ A₂, x = x₁ + x₂) → ∀ y, (∃ y₁ ∈ A₁, ∃ y₂ ∈ A₂, y = y₁ + y₂) →
                  ∀ u, y u < x u → ∃ v, x v < y v ∧
                    ∃ z₁ ∈ A₁, ∃ z₂ ∈ A₂, x - chi u + chi v = z₁ + z₂ := by
                intro A₁ A₂ h₁ h₂ x ⟨x₁, hx₁, x₂, hx₂, hx⟩ y ⟨y₁, hy₁, y₂, hy₂, hy⟩ u hu
                have key : ∀ n : ℕ, ∀ a₁ ∈ A₁, ∀ a₂ ∈ A₂, ∀ w : V, a₁ + a₂ = x - chi u + chi w →
                    y w < (x - chi u + chi w) w → N (a₁ - y₁) + N (a₂ - y₂) ≤ n →
                    ∃ v, x v < y v ∧ ∃ z₁ ∈ A₁, ∃ z₂ ∈ A₂, x - chi u + chi v = z₁ + z₂ := by
                  intro n
                  induction n with
                  | zero =>
                    intro a₁ ha₁ a₂ ha₂ w hw hyw hn
                    exfalso
                    have e1 : (a₁ - y₁) w = 0 := by
                      have : N (a₁ - y₁) = 0 := by omega
                      have := (Finset.sum_eq_zero_iff.mp this) w (Finset.mem_univ _)
                      omega
                    have e2 : (a₂ - y₂) w = 0 := by
                      have : N (a₂ - y₂) = 0 := by omega
                      have := (Finset.sum_eq_zero_iff.mp this) w (Finset.mem_univ _)
                      omega
                    rw [← hw, hy] at hyw
                    simp only [Pi.sub_apply, Pi.add_apply] at e1 e2 hyw
                    omega
                  | succ n ih =>
                    intro a₁ ha₁ a₂ ha₂ w hw hyw hn
                    have hstop : ∀ w' : V, ¬ (y w' < (x - chi u + chi w') w') → x w' < y w' := by
                      intro w' h
                      simp only [Pi.sub_apply, Pi.add_apply, chi_self] at h
                      by_cases hw' : w' = u
                      · subst hw'; rw [chi_self] at h; omega
                      · rw [chi_ne u w' hw'] at h; omega
                    have hor : y₁ w < a₁ w ∨ y₂ w < a₂ w := by
                      by_contra hcon
                      push Not at hcon
                      rw [← hw, hy] at hyw
                      simp only [Pi.add_apply] at hyw
                      omega
                    rcases hor with hlt | hlt
                    · obtain ⟨w', hw', hmem⟩ := h₁ a₁ ha₁ y₁ hy₁ w hlt
                      have hs : (a₁ - chi w + chi w') + a₂ = x - chi u + chi w' := by
                        have : (a₁ - chi w + chi w') + a₂ = (a₁ + a₂) - chi w + chi w' := by abel
                        rw [this, hw]; abel
                      by_cases hc : y w' < (x - chi u + chi w') w'
                      · refine ih _ hmem a₂ ha₂ w' hs hc ?_
                        have := hN a₁ y₁ w w' hlt hw'
                        omega
                      · exact ⟨w', hstop w' hc, _, hmem, a₂, ha₂, hs.symm⟩
                    · obtain ⟨w', hw', hmem⟩ := h₂ a₂ ha₂ y₂ hy₂ w hlt
                      have hs : a₁ + (a₂ - chi w + chi w') = x - chi u + chi w' := by
                        have : a₁ + (a₂ - chi w + chi w') = (a₁ + a₂) - chi w + chi w' := by abel
                        rw [this, hw]; abel
                      by_cases hc : y w' < (x - chi u + chi w') w'
                      · refine ih a₁ ha₁ _ hmem w' hs hc ?_
                        have := hN a₂ y₂ w w' hlt hw'
                        omega
                      · exact ⟨w', hstop w' hc, a₁, ha₁, _, hmem, hs.symm⟩
                refine key _ x₁ hx₁ x₂ hx₂ u ?_ ?_ le_rfl
                · rw [hx]; abel
                · have : x - chi u + chi u = x := by abel
                  rw [this]; exact hu
              -- separation lemma for a set with both exchange properties
              have hsep : ∀ D : Set (V → ℤ),
                  (∀ x ∈ D, ∀ y ∈ D, ∀ u, y u < x u → ∃ v, x v < y v ∧ x - chi u + chi v ∈ D) →
                  (∀ x ∈ D, ∀ y ∈ D, ∀ u, y u < x u → ∃ v, x v < y v ∧ y - chi v + chi u ∈ D) →
                  ∀ z ∈ D, (∀ y ∈ D, N z ≤ N y) → (∃ u, 0 < z u) →
                  ∃ T : Finset V, ∀ y ∈ D, 1 ≤ ∑ v ∈ T, y v := by
                intro D hm hp z hz hmin ⟨u₀, hu₀⟩
                let T : Finset V := Finset.univ.filter
                  (fun v => 0 < z v ∨ ∃ u, 0 < z u ∧ z - chi u + chi v ∈ D)
                have hT : ∀ v, v ∈ T ↔ (0 < z v ∨ ∃ u, 0 < z u ∧ z - chi u + chi v ∈ D) := fun v => by
                  simp [T]
                have hTnn : ∀ v ∈ T, 0 ≤ z v := by
                  intro v hv
                  by_contra hneg
                  push Not at hneg
                  rcases (hT v).1 hv with h | ⟨u, hu, hmem⟩
                  · omega
                  · have h1 := hN z 0 u v (by simpa using hu) (by simpa using hneg)
                    simp only [sub_zero] at h1
                    have h2 := hmin _ hmem
                    omega
                have hzT : 1 ≤ ∑ v ∈ T, z v := by
                  have : z u₀ ≤ ∑ v ∈ T, z v :=
                    Finset.single_le_sum hTnn ((hT u₀).2 (Or.inl hu₀))
                  omega
                have hloc : ∀ a ∈ T, ∀ b, b ∉ T → z - chi a + chi b ∉ D := by
                  intro a ha b hb hmem
                  by_cases ha0 : 0 < z a
                  · exact hb ((hT b).2 (Or.inr ⟨a, ha0, hmem⟩))
                  rcases (hT a).1 ha with h | ⟨c, hc, hcm⟩
                  · exact ha0 h
                  have hca : c ≠ a := by rintro rfl; exact ha0 hc
                  have hcT : c ∈ T := (hT c).2 (Or.inl hc)
                  have hba : b ≠ a := by rintro rfl; exact hb ha
                  have hbc : b ≠ c := by rintro rfl; exact hb hcT
                  obtain ⟨v, hv, hvm⟩ := hm _ hmem _ hcm c (by
                    simp only [Pi.sub_apply, Pi.add_apply, chi_self]
                    rw [chi_ne a c hca, chi_ne b c hbc.symm]; omega)
                  have hva : v = a := by
                    by_contra hva
                    simp only [Pi.sub_apply, Pi.add_apply] at hv
                    rw [chi_ne a v hva] at hv
                    have h1 := chi_nn b v
                    have h2 := chi_nn c v
                    omega
                  subst hva
                  have e : z - chi v + chi b - chi c + chi v = z - chi c + chi b := by abel
                  rw [e] at hvm
                  exact hb ((hT b).2 (Or.inr ⟨c, hc, hvm⟩))
                refine ⟨T, fun y hy => ?_⟩
                have key : ∀ n : ℕ, ∀ z' ∈ D, ∑ v ∈ T, z' v = ∑ v ∈ T, z v →
                    (∀ a ∈ T, ∀ b, b ∉ T → z' - chi a + chi b ∉ D) → N (z' - y) ≤ n →
                    ∑ v ∈ T, z v ≤ ∑ v ∈ T, y v := by
                  intro n
                  induction n with
                  | zero =>
                    intro z' hz' hs hl hn
                    rw [← hs]
                    refine Finset.sum_le_sum fun i _ => ?_
                    have h0 : N (z' - y) = 0 := by omega
                    have := (Finset.sum_eq_zero_iff.mp h0) i (Finset.mem_univ _)
                    simp only [Pi.sub_apply] at this
                    omega
                  | succ n ih =>
                    intro z' hz' hs hl hn
                    by_contra hcon
                    push Not at hcon
                    rw [← hs] at hcon
                    obtain ⟨u, huT, hu⟩ := Finset.exists_lt_of_sum_lt hcon
                    obtain ⟨v, hv, hmem⟩ := hm z' hz' y hy u hu
                    have hvT : v ∈ T := by
                      by_contra h
                      exact hl u huT v h hmem
                    have hs' : ∑ i ∈ T, (z' - chi u + chi v) i = ∑ i ∈ T, z i := by
                      simp only [Pi.sub_apply, Pi.add_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib]
                      rw [chi_sum u T huT, chi_sum v T hvT, hs]; ring
                    have hle' := ih _ hmem hs' (by
                      intro a ha b hb hx1
                      have hbu : b ≠ u := by rintro rfl; exact hb huT
                      have hbv : b ≠ v := by rintro rfl; exact hb hvT
                      have hba : b ≠ a := by rintro rfl; exact hb ha
                      obtain ⟨w, hw, hwm⟩ := hp _ hx1 z' hz' b (by
                        simp only [Pi.sub_apply, Pi.add_apply, chi_self]
                        rw [chi_ne u b hbu, chi_ne v b hbv, chi_ne a b hba]; omega)
                      have hwT : w ∈ T := by
                        by_contra hwT
                        have hwu : w ≠ u := by rintro rfl; exact hwT huT
                        have hwa : w ≠ a := by rintro rfl; exact hwT ha
                        simp only [Pi.sub_apply, Pi.add_apply] at hw
                        rw [chi_ne u w hwu, chi_ne a w hwa] at hw
                        have h1 := chi_nn b w
                        have h2 := chi_nn v w
                        omega
                      exact hl w hwT b hb hwm) (by
                      have := hN z' y u v hu hv
                      omega)
                    rw [hs] at hcon
                    omega
                exact hzT.trans (key _ z hz rfl hloc le_rfl)
              -- pairing facts
              have pair_add : ∀ (p : V → ℝ) (a b : V → ℤ), pairing p (toReal (a + b)) =
                  pairing p (toReal a) + pairing p (toReal b) := by
                intro p a b
                simp only [pairing, toReal, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun i _ => ?_
                push_cast [Pi.add_apply]; ring
              -- argmax sets have the simultaneous exchange property
              have hargmax : ∀ (B : Finset (V → ℤ)) (g : (V → ℤ) → ℝ), SatisfiesEXC B g → ∀ p : V → ℝ,
                  ∀ x, (x ∈ B ∧ ∀ y ∈ B, g y + pairing p (toReal y) ≤ g x + pairing p (toReal x)) →
                  ∀ y, (y ∈ B ∧ ∀ x ∈ B, g x + pairing p (toReal x) ≤ g y + pairing p (toReal y)) →
                  ∀ u, y u < x u → ∃ v, x v < y v ∧
                    (x - chi u + chi v ∈ B ∧ ∀ y ∈ B, g y + pairing p (toReal y) ≤
                      g (x - chi u + chi v) + pairing p (toReal (x - chi u + chi v))) ∧
                    (y - chi v + chi u ∈ B ∧ ∀ x ∈ B, g x + pairing p (toReal x) ≤
                      g (y - chi v + chi u) + pairing p (toReal (y - chi v + chi u))) := by
                intro B g hg p x ⟨hx, hxm⟩ y ⟨hy, hym⟩ u hu
                obtain ⟨v, hv, h1, h2, h3⟩ := hg x hx y hy u (by simpa using hu)
                have e : y + chi u - chi v = y - chi v + chi u := by abel
                rw [e] at h2 h3
                have e2 : pairing p (toReal (x - chi u + chi v)) + pairing p (toReal (y - chi v + chi u))
                    = pairing p (toReal x) + pairing p (toReal y) := by
                  rw [← pair_add, ← pair_add]
                  congr 2; abel
                have a1 := hxm _ h1
                have a2 := hym _ h2
                have a3 := hxm _ h2
                refine ⟨v, by simpa using hv, ⟨h1, fun w hw => ?_⟩, ⟨h2, fun w hw => ?_⟩⟩
                · have := hxm _ hw
                  linarith
                · have := hym _ hw
                  linarith
              -- the core claim
              have core : ∃ xs ∈ B₁ ∩ B₂, ζ xs ≤ ω xs := by
                have hne : (B₁ ×ˢ B₂).Nonempty := hB₁.1.product hB₂.1
                let val : (V → ℤ) × (V → ℤ) → (V → ℝ) → ℝ := fun xy p =>
                  (ω xy.1 - pairing p (toReal xy.1)) + (pairing p (toReal xy.2) - ζ xy.2)
                let F : (V → ℝ) → ℝ := fun p => (B₁ ×ˢ B₂).sup' hne (fun xy => val xy p)
                have hvalF : ∀ x ∈ B₁, ∀ y ∈ B₂, ∀ p, val (x, y) p ≤ F p := fun x hx y hy p =>
                  Finset.le_sup' (fun xy => val xy p) (Finset.mk_mem_product hx hy)
                have hFex : ∀ p, ∃ x ∈ B₁, ∃ y ∈ B₂, F p = val (x, y) p := by
                  intro p
                  obtain ⟨⟨x, y⟩, hxy, h⟩ := Finset.exists_mem_eq_sup' hne (fun xy => val xy p)
                  rw [Finset.mem_product] at hxy
                  exact ⟨x, hxy.1, y, hxy.2, h⟩
                have hF0 : ∀ p, 0 ≤ F p := by
                  intro p
                  have : Nonempty (B₁ : Set (V → ℤ)) := hB₁.1.to_subtype
                  have : Nonempty (B₂ : Set (V → ℤ)) := hB₂.1.to_subtype
                  obtain ⟨x, hx⟩ := exists_eq_ciInf_of_finite
                    (f := fun x : (B₁ : Set (V → ℤ)) => pairing p (toReal (x : V → ℤ)) - ω x)
                  obtain ⟨y, hy⟩ := exists_eq_ciSup_of_finite
                    (f := fun x : (B₂ : Set (V → ℤ)) => pairing p (toReal (x : V → ℤ)) - ζ x)
                  have h := hle p
                  unfold concaveConj convexConj at h
                  rw [← hx, ← hy] at h
                  have h2 := hvalF x x.2 y y.2 p
                  simp only [val] at h2
                  linarith
                have hpc : ∀ b : V → ℝ, Continuous (fun p : V → ℝ => pairing p b) := by
                  intro b
                  unfold pairing
                  fun_prop
                have hFc : Continuous F := by
                  refine Continuous.finset_sup'_apply hne ?_
                  intro xy _
                  exact (continuous_const.sub (hpc _)).add ((hpc _).sub continuous_const)
                -- constants
                obtain ⟨C, hC⟩ : ∃ C, C = F 0 := ⟨_, rfl⟩
                have hC0 : 0 ≤ C := hC ▸ hF0 0
                let n : ℝ := (Fintype.card V : ℝ)
                have hn0 : 0 ≤ n := Nat.cast_nonneg _
                obtain ⟨s, hs⟩ : ∃ s : ℝ, s = 1 / (4 * (C + 1)) := ⟨_, rfl⟩
                have hs0 : 0 < s := by rw [hs]; positivity
                obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = s / (4 * (n + 1)) := ⟨_, rfl⟩
                have hε0 : 0 < ε := by rw [hε]; positivity
                let Q : (V → ℝ) → ℝ := fun p => ∑ v, p v ^ 2
                have hQc : Continuous Q := by
                  simp only [Q]; fun_prop
                have hQ0 : Q 0 = 0 := by simp [Q]
                have hQnn : ∀ p, 0 ≤ Q p := fun p => Finset.sum_nonneg fun i _ => sq_nonneg _
                obtain ⟨p, hp⟩ : ∃ p, ∀ p', F p + ε * Q p ≤ F p' + ε * Q p' := by
                  let R : ℝ := C / ε + 1
                  have hR1 : 1 ≤ R := by
                    have : 0 ≤ C / ε := by positivity
                    simp only [R]; linarith
                  have hK : IsCompact (Metric.closedBall (0 : V → ℝ) R) := isCompact_closedBall _ _
                  obtain ⟨p, hpK, hpm⟩ := hK.exists_isMinOn ⟨0, by simp; linarith⟩
                    ((hFc.add (continuous_const.mul hQc)).continuousOn (s := Metric.closedBall (0 : V → ℝ) R)
                      : ContinuousOn (fun p => F p + ε * Q p) _)
                  have hp0 : F p + ε * Q p ≤ C := by
                    have := hpm (show (0 : V → ℝ) ∈ Metric.closedBall (0 : V → ℝ) R by simp; linarith)
                    have this' : F p + ε * Q p ≤ F 0 + ε * Q 0 := this
                    rw [hQ0, ← hC] at this'
                    linarith
                  refine ⟨p, fun p' => ?_⟩
                  by_cases hp' : p' ∈ Metric.closedBall (0 : V → ℝ) R
                  · exact hpm hp'
                  · have h1 : ¬ ∀ v, ‖p' v‖ ≤ R := by
                      intro h
                      apply hp'
                      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by linarith)]
                      exact h
                    push Not at h1
                    obtain ⟨v, hv⟩ := h1
                    have h2 : p' v ^ 2 ≤ Q p' :=
                      Finset.single_le_sum (f := fun v => p' v ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ v)
                    have h3 : R ≤ p' v ^ 2 := by
                      have : p' v ^ 2 = ‖p' v‖ ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
                      rw [this]
                      nlinarith
                    have h4 : C ≤ ε * R := by
                      have : ε * R = C + ε := by simp only [R]; field_simp
                      linarith
                    have h5 : ε * R ≤ ε * Q p' := mul_le_mul_of_nonneg_left (h3.trans h2) hε0.le
                    have := hF0 p'
                    linarith
                have hpC : ε * Q p ≤ C := by
                  have := hp 0
                  rw [hQ0, ← hC] at this
                  have := hF0 p
                  linarith
                -- argmax sets
                let A₁ : Set (V → ℤ) := {x | x ∈ B₁ ∧ ∀ y ∈ B₁, ω y + pairing (-p) (toReal y) ≤
                  ω x + pairing (-p) (toReal x)}
                let A₂ : Set (V → ℤ) := {x | x ∈ B₂ ∧ ∀ y ∈ B₂, -ζ y + pairing p (toReal y) ≤
                  -ζ x + pairing p (toReal x)}
                have hneg : ∀ b, pairing (-p) b = - pairing p b := fun b => by
                  simp [pairing]
                obtain ⟨m₁, hm₁⟩ := B₁.exists_max_image (fun x => ω x + pairing (-p) (toReal x)) hB₁.1
                obtain ⟨m₂, hm₂⟩ := B₂.exists_max_image (fun x => -ζ x + pairing p (toReal x)) hB₂.1
                have hm₁A : m₁ ∈ A₁ := hm₁
                have hm₂A : m₂ ∈ A₂ := hm₂
                have hFA : ∀ x ∈ A₁, ∀ y ∈ A₂, F p = val (x, y) p := by
                  intro x hx y hy
                  refine le_antisymm ?_ (hvalF x hx.1 y hy.1 p)
                  obtain ⟨x', hx', y', hy', h⟩ := hFex p
                  have h1 := hx.2 x' hx'
                  have h2 := hy.2 y' hy'
                  rw [hneg, hneg] at h1
                  rw [h]
                  simp only [val]
                  linarith
                have hFA' : ∀ x ∈ B₁, ∀ y ∈ B₂, F p = val (x, y) p → x ∈ A₁ ∧ y ∈ A₂ := by
                  intro x hx y hy h
                  refine ⟨⟨hx, fun x' hx' => ?_⟩, ⟨hy, fun y' hy' => ?_⟩⟩
                  · have := hvalF x' hx' y hy p
                    rw [h] at this
                    simp only [val] at this
                    rw [hneg, hneg]
                    linarith
                  · have := hvalF x hx y' hy' p
                    rw [h] at this
                    simp only [val] at this
                    linarith
                have hx1 := hargmax B₁ ω hω (-p)
                have hx2 := hargmax B₂ (fun x => -ζ x) hζ p
                -- the four one-sided exchange properties
                have e1m : ∀ x ∈ A₁, ∀ y ∈ A₁, ∀ u, y u < x u →
                    ∃ v, x v < y v ∧ x - chi u + chi v ∈ A₁ := by
                  intro x hx y hy u hu
                  obtain ⟨v, hv, h, _⟩ := hx1 x hx y hy u hu
                  exact ⟨v, hv, h⟩
                have e2m : ∀ x ∈ A₂, ∀ y ∈ A₂, ∀ u, y u < x u →
                    ∃ v, x v < y v ∧ x - chi u + chi v ∈ A₂ := by
                  intro x hx y hy u hu
                  obtain ⟨v, hv, h, _⟩ := hx2 x hx y hy u hu
                  exact ⟨v, hv, h⟩
                have e1p : ∀ x ∈ {x | -x ∈ A₁}, ∀ y ∈ {x | -x ∈ A₁}, ∀ u, y u < x u →
                    ∃ v, x v < y v ∧ x - chi u + chi v ∈ {x | -x ∈ A₁} := by
                  intro x hx y hy u hu
                  obtain ⟨v, hv, _, h⟩ := hx1 (-y) hy (-x) hx u (by simpa using hu)
                  refine ⟨v, by simpa using hv, ?_⟩
                  have e : -(x - chi u + chi v) = -x - chi v + chi u := by abel
                  show -(x - chi u + chi v) ∈ A₁
                  rw [e]; exact h
                have e2p : ∀ x ∈ {x | -x ∈ A₂}, ∀ y ∈ {x | -x ∈ A₂}, ∀ u, y u < x u →
                    ∃ v, x v < y v ∧ x - chi u + chi v ∈ {x | -x ∈ A₂} := by
                  intro x hx y hy u hu
                  obtain ⟨v, hv, _, h⟩ := hx2 (-y) hy (-x) hx u (by simpa using hu)
                  refine ⟨v, by simpa using hv, ?_⟩
                  have e : -(x - chi u + chi v) = -x - chi v + chi u := by abel
                  show -(x - chi u + chi v) ∈ A₂
                  rw [e]; exact h
                -- the difference set
                let D : Set (V → ℤ) := {z | ∃ x ∈ A₁, ∃ y ∈ {x | -x ∈ A₂}, z = x + y}
                let D' : Set (V → ℤ) := {z | ∃ x ∈ {x | -x ∈ A₁}, ∃ y ∈ A₂, z = x + y}
                have hDD' : ∀ z, z ∈ D' ↔ -z ∈ D := by
                  intro z
                  constructor
                  · rintro ⟨x, hx, y, hy, rfl⟩
                    exact ⟨-x, hx, -y, by simpa using hy, by abel⟩
                  · rintro ⟨x, hx, y, hy, h⟩
                    refine ⟨-x, by simpa using hx, -y, hy, ?_⟩
                    rw [← neg_neg z, h]; abel
                have hDm := hsum A₁ {x | -x ∈ A₂} e1m e2p
                have hD'm := hsum {x | -x ∈ A₁} A₂ e1p e2m
                have hDp : ∀ x ∈ D, ∀ y ∈ D, ∀ u, y u < x u →
                    ∃ v, x v < y v ∧ y - chi v + chi u ∈ D := by
                  intro x hx y hy u hu
                  obtain ⟨v, hv, h⟩ := hD'm (-y) ((hDD' _).2 (by simpa using hy)) (-x)
                    ((hDD' _).2 (by simpa using hx)) u (by simpa using hu)
                  refine ⟨v, by simpa using hv, ?_⟩
                  have h' := (hDD' _).1 h
                  have e : -(-y - chi u + chi v) = y - chi v + chi u := by abel
                  rwa [e] at h'
                have hD'p : ∀ x ∈ D', ∀ y ∈ D', ∀ u, y u < x u →
                    ∃ v, x v < y v ∧ y - chi v + chi u ∈ D' := by
                  intro x hx y hy u hu
                  obtain ⟨v, hv, h⟩ := hDm (-y) ((hDD' _).1 hy) (-x) ((hDD' _).1 hx) u (by simpa using hu)
                  refine ⟨v, by simpa using hv, ?_⟩
                  rw [hDD']
                  have e : -(y - chi v + chi u) = -y - chi u + chi v := by abel
                  rw [e]; exact h
                have hDmem : ∀ x ∈ A₁, ∀ y ∈ A₂, x - y ∈ D := fun x hx y hy =>
                  ⟨x, hx, -y, by simpa using hy, by abel⟩
                by_cases h0 : (0 : V → ℤ) ∈ D
                · obtain ⟨x, hx, y, hy, h⟩ := h0
                  have hxy : -y = x := by
                    have := eq_neg_of_add_eq_zero_left h.symm
                    exact this.symm
                  have hy' : x ∈ A₂ := hxy ▸ hy
                  refine ⟨x, Finset.mem_inter.2 ⟨hx.1, hy'.1⟩, ?_⟩
                  have h1 := hFA x hx x hy'
                  have h2 := hF0 p
                  simp only [val] at h1
                  linarith
                exfalso
                -- descent direction
                obtain ⟨q, hq1, hqD⟩ : ∃ q : V → ℤ, (∀ v, q v ^ 2 ≤ 1) ∧
                    ∀ x ∈ A₁, ∀ y ∈ A₂, 1 ≤ ∑ v, q v * (x - y) v := by
                  obtain ⟨z, hz, hzmin⟩ : ∃ z ∈ D, ∀ y ∈ D, N z ≤ N y := by
                    have hne' : D.Nonempty := ⟨_, hDmem m₁ hm₁A m₂ hm₂A⟩
                    refine ⟨Function.argminOn N D hne', Function.argminOn_mem _ _ _, fun y hy => ?_⟩
                    exact Function.argminOn_le N D hy
                  have hNneg : ∀ a, N (-a) = N a := fun a => by simp [N]
                  have hz0 : ∃ u, z u ≠ 0 := by
                    by_contra hcon
                    push Not at hcon
                    have : z = 0 := funext hcon
                    exact h0 (this ▸ hz)
                  obtain ⟨u, hu⟩ := hz0
                  rcases lt_or_gt_of_ne hu with hu | hu
                  · obtain ⟨T, hT⟩ := hsep D' hD'm hD'p (-z) ((hDD' _).2 (by simpa using hz)) (by
                      intro y hy
                      rw [hNneg, ← hNneg y]
                      exact hzmin _ ((hDD' _).1 hy)) ⟨u, by simpa using hu⟩
                    refine ⟨fun v => if v ∈ T then -1 else 0, fun v => by dsimp only; split_ifs <;> norm_num, ?_⟩
                    intro x hx y hy
                    have := hT (-(x - y)) ((hDD' _).2 (by simpa using hDmem x hx y hy))
                    refine this.trans (le_of_eq ?_)
                    simp only [ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter, Pi.neg_apply]
                    exact Finset.sum_congr rfl fun i _ => by ring
                  · obtain ⟨T, hT⟩ := hsep D hDm hDp z hz hzmin ⟨u, hu⟩
                    refine ⟨fun v => if v ∈ T then 1 else 0, fun v => by dsimp only; split_ifs <;> norm_num, ?_⟩
                    intro x hx y hy
                    have := hT (x - y) (hDmem x hx y hy)
                    refine this.trans (le_of_eq ?_)
                    simp only [ite_mul, zero_mul, one_mul, Finset.sum_ite_mem, Finset.univ_inter]
                let qr : V → ℝ := toReal q
                let ip : ℝ := ∑ v, p v * qr v
                have hqr1 : Q qr ≤ n := by
                  have : Q qr ≤ ∑ v : V, (1 : ℝ) := Finset.sum_le_sum fun v _ => by
                    simp only [qr, toReal]
                    exact_mod_cast hq1 v
                  simpa [n] using this
                have hQt : ∀ t : ℝ, Q (p + t • qr) = Q p + 2 * t * ip + t ^ 2 * Q qr := by
                  intro t
                  simp only [Q, ip, Finset.mul_sum, ← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl fun v _ => ?_
                  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
                have hip : 2 * ε * ip ≤ 1 / 2 := by
                  have h1 : 2 * ip ≤ s * Q p + Q qr / s := by
                    simp only [Q, ip, Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
                    refine Finset.sum_le_sum fun v _ => ?_
                    have h : 0 ≤ (s * p v - qr v) ^ 2 / s := by positivity
                    have e : (s * p v - qr v) ^ 2 / s = s * p v ^ 2 + qr v ^ 2 / s - 2 * (p v * qr v) := by
                      field_simp; ring
                    linarith
                  have h2 : s * (ε * Q p) ≤ 1 / 4 := by
                    have : s * (ε * Q p) ≤ s * C := mul_le_mul_of_nonneg_left hpC hs0.le
                    have h3 : s * C ≤ 1 / 4 := by
                      rw [hs, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
                      linarith
                    linarith
                  have h3 : ε * (Q qr / s) ≤ 1 / 4 := by
                    have : ε * (Q qr / s) = Q qr / (4 * (n + 1)) := by rw [hε]; field_simp
                    rw [this, div_le_div_iff₀ (by positivity) (by norm_num)]
                    linarith
                  have h4 := mul_le_mul_of_nonneg_left h1 hε0.le
                  nlinarith
                have hvalt : ∀ x y t, val (x, y) (p + t • qr) = val (x, y) p - t * ((∑ v, q v * (x - y) v : ℤ) : ℝ) := by
                  intro x y t
                  have h1 : ∀ b : V → ℝ, pairing (p + t • qr) b = pairing p b + t * pairing qr b := by
                    intro b
                    simp only [pairing, Finset.mul_sum, ← Finset.sum_add_distrib]
                    refine Finset.sum_congr rfl fun v _ => ?_
                    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
                  have h2 : ((∑ v, q v * (x - y) v : ℤ) : ℝ) = pairing qr (toReal x) - pairing qr (toReal y) := by
                    simp only [pairing, ← Finset.sum_sub_distrib, qr, toReal]
                    push_cast [Pi.sub_apply]
                    exact Finset.sum_congr rfl fun v _ => by ring
                  rw [h2]
                  simp only [val, h1]
                  ring
                have hev : ∀ xy ∈ B₁ ×ˢ B₂, ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
                    val xy (p + t • qr) ≤ F p - t := by
                  rintro ⟨x, y⟩ hxy
                  rw [Finset.mem_product] at hxy
                  by_cases hact : F p = val (x, y) p
                  · obtain ⟨hx, hy⟩ := hFA' x hxy.1 y hxy.2 hact
                    have h1 : (1 : ℝ) ≤ ((∑ v, q v * (x - y) v : ℤ) : ℝ) := by exact_mod_cast hqD x hx y hy
                    filter_upwards [self_mem_nhdsWithin] with t ht
                    rw [hvalt, hact]
                    have ht' : 0 < t := ht
                    nlinarith
                  · have hlt : val (x, y) p < F p := lt_of_le_of_ne (hvalF x hxy.1 y hxy.2 p) (Ne.symm hact)
                    have hc : Continuous (fun t : ℝ => val (x, y) (p + t • qr) - (F p - t)) := by
                      simp only [hvalt]; fun_prop
                    have h2 : ∀ᶠ t : ℝ in nhds 0, val (x, y) (p + t • qr) - (F p - t) < 0 := by
                      refine hc.continuousAt.eventually_lt continuousAt_const ?_
                      simp; exact hlt
                    filter_upwards [h2.filter_mono nhdsWithin_le_nhds] with t ht
                    linarith
                have hev2 : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), ε * (t * Q qr) < 1 / 2 := by
                  have hc : Continuous (fun t : ℝ => ε * (t * Q qr)) := by fun_prop
                  have h2 : ∀ᶠ t : ℝ in nhds 0, ε * (t * Q qr) < 1 / 2 := by
                    refine hc.continuousAt.eventually_lt continuousAt_const ?_
                    simp
                  exact h2.filter_mono nhdsWithin_le_nhds
                obtain ⟨t, ht1, ht2, ht3⟩ := (((Filter.eventually_all_finset _).2 hev).and
                  (hev2.and self_mem_nhdsWithin)).exists
                have ht0 : 0 < t := ht3
                obtain ⟨x, hx, y, hy, hxy⟩ := hFex (p + t • qr)
                have hFt : F (p + t • qr) ≤ F p - t := by
                  rw [hxy]; exact ht1 (x, y) (Finset.mk_mem_product hx hy)
                have hfin := hp (p + t • qr)
                rw [hQt] at hfin
                have h6 : t * (2 * ε * ip) ≤ t * (1 / 2) := mul_le_mul_of_nonneg_left hip ht0.le
                have h7 : t * (ε * (t * Q qr)) < t * (1 / 2) := mul_lt_mul_of_pos_left ht2 ht0
                nlinarith
              -- conclusion
              obtain ⟨xs, hxs, hval⟩ := core
              have hx₁ := (Finset.mem_inter.1 hxs).1
              have hx₂ := (Finset.mem_inter.1 hxs).2
              have hfin : ∀ p : V → ℝ, concaveConj B₁ ω p ≤ -ω xs + pairing p (toReal xs) ∧
                  -ω xs + pairing p (toReal xs) ≤ convexConj B₂ ζ p := by
                intro p
                constructor
                · have : concaveConj B₁ ω p ≤ pairing p (toReal xs) - ω xs :=
                    ciInf_le (Set.finite_range _).bddBelow (⟨xs, hx₁⟩ : (B₁ : Set (V → ℤ)))
                  linarith
                · have : pairing p (toReal xs) - ζ xs ≤ convexConj B₂ ζ p :=
                    le_ciSup (f := fun x : (B₂ : Set (V → ℤ)) => pairing p (toReal (x : V → ℤ)) - ζ x)
                      (Set.finite_range _).bddAbove (⟨xs, hx₂⟩ : (B₂ : Set (V → ℤ)))
                  linarith
              refine ⟨⟨-ω xs, xs, hxs, hfin⟩, fun hi₁ _ => ?_⟩
              obtain ⟨k, hk⟩ := hi₁ xs hx₁
              refine ⟨-k, xs, hxs, fun p => ?_⟩
              have := hfin p
              rw [hk] at this
              push_cast
              exact this
            -- basic: conjugate is below each term
            have hle : ∀ (B : Finset (V → ℤ)) (g : (V → ℤ) → ℝ) (q : V → ℝ) (x : V → ℤ), x ∈ B →
                concaveConj B g q ≤ pairing q (toReal x) - g x := by
              intro B g q x hx
              unfold concaveConj
              exact ciInf_le (Set.finite_range _).bddBelow (⟨x, hx⟩ : (B : Set (V → ℤ)))
            have hpair : ∀ (q₁ q₂ : V → ℝ) (b : V → ℝ), pairing (q₁ + q₂) b = pairing q₁ b + pairing q₂ b := by
              intro q₁ q₂ b
              unfold pairing
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl (fun v _ => by simp [Pi.add_apply]; ring)
            -- weak duality
            have hweak : ∀ (p₁ p₂ : V → ℝ), concaveConj B₁ ω₁ p₁ + concaveConj B₂ ω₂ p₂ ≤
                concaveConj (B₁ ∩ B₂) (fun x => ω₁ x + ω₂ x) (p₁ + p₂) := by
              intro p₁ p₂
              unfold concaveConj
              have : Nonempty ((B₁ ∩ B₂ : Finset (V → ℤ)) : Set (V → ℤ)) := by
                obtain ⟨x, hx⟩ := hne
                exact ⟨⟨x, hx⟩⟩
              apply le_ciInf
              rintro ⟨x, hx⟩
              have hx' : x ∈ B₁ ∩ B₂ := hx
              rw [Finset.mem_inter] at hx'
              have h1 := hle B₁ ω₁ p₁ x hx'.1
              have h2 := hle B₂ ω₂ p₂ x hx'.2
              unfold concaveConj at h1 h2
              simp only [hpair]
              linarith
            have hpsub : ∀ (q₁ q₂ : V → ℝ) (b : V → ℝ), pairing (q₁ - q₂) b = pairing q₁ b - pairing q₂ b := by
              intro q₁ q₂ b
              unfold pairing
              rw [← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl (fun v _ => by simp [Pi.sub_apply]; ring)
            have hge : ∀ (B : Finset (V → ℤ)) (g : (V → ℤ) → ℝ) (q : V → ℝ) (c : ℝ), B.Nonempty →
                (∀ x ∈ B, c ≤ pairing q (toReal x) - g x) → c ≤ concaveConj B g q := by
              intro B g q c hB h
              unfold concaveConj
              have : Nonempty (B : Set (V → ℤ)) := by
                obtain ⟨x, hx⟩ := hB
                exact ⟨⟨x, hx⟩⟩
              apply le_ciInf
              rintro ⟨x, hx⟩
              exact h x hx
            -- pairing with an exchanged pair is invariant
            have hpex : ∀ (q : V → ℝ) (x y a b : V → ℤ),
                pairing q (toReal (x - a + b)) + pairing q (toReal (y + a - b)) =
                  pairing q (toReal x) + pairing q (toReal y) := by
              intro q x y a b
              unfold pairing toReal
              rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl (fun v _ => by simp [Pi.add_apply, Pi.sub_apply]; ring)
            -- the M-concave intersection theorem (weight splitting), real and integral versions
            -- local optimality implies global optimality for M-concave functions
            have hlocglob : ∀ (B : Finset (V → ℤ)) (ω : (V → ℤ) → ℝ), SatisfiesEXC B ω →
                ∀ x ∈ B, (∀ u v : V, x - chi u + chi v ∈ B → ω (x - chi u + chi v) ≤ ω x) →
                ∀ y ∈ B, ω y ≤ ω x := by
              intro B ω hω x hx hlocal
              have key : ∀ n : ℕ, ∀ y ∈ B, (∑ w, |y w - x w|).toNat = n → ω y ≤ ω x := by
                intro n
                induction n using Nat.strong_induction_on with
                | _ n ih =>
                  intro y hy hn
                  by_contra hlt
                  push_neg at hlt
                  have hyx : y ≠ x := by rintro rfl; exact lt_irrefl _ hlt
                  have hpos : ∃ u, 0 < (y - x) u := by
                    obtain ⟨w, hw⟩ : ∃ w, y w ≠ x w := by
                      by_contra h; push_neg at h; exact hyx (funext h)
                    rcases lt_or_gt_of_ne hw with h | h
                    · obtain ⟨v, hv, -⟩ := hω x hx y hy w (by simp; omega)
                      exact ⟨v, by simp at hv ⊢; omega⟩
                    · exact ⟨w, by simp; omega⟩
                  obtain ⟨u, hu⟩ := hpos
                  obtain ⟨v, hv, hy', hx', hex⟩ := hω y hy x hx u hu
                  have huv : u ≠ v := by rintro rfl; omega
                  have e : x + chi u - chi v = x - chi v + chi u := by abel
                  rw [e] at hx' hex
                  have h1 := hlocal v u hx'
                  have hgt : ω x < ω (y - chi u + chi v) := by linarith
                  have hcoord : ∀ w, |(y - chi u + chi v) w - x w| ≤ |y w - x w| := by
                    intro w
                    simp only [Pi.sub_apply, Pi.add_apply, chi, Pi.single_apply] at hu hv ⊢
                    by_cases hwu : w = u
                    · subst hwu; simp [huv]; rw [abs_of_pos hu, abs_of_nonneg (by omega)]; omega
                    · by_cases hwv : w = v
                      · subst hwv; simp [hwu]; rw [abs_of_neg hv, abs_of_nonpos (by omega)]; omega
                      · simp [hwu, hwv]
                  have hlt' : ∑ w, |(y - chi u + chi v) w - x w| < ∑ w, |y w - x w| := by
                    apply Finset.sum_lt_sum (fun w _ => hcoord w)
                    refine ⟨u, Finset.mem_univ _, ?_⟩
                    simp only [Pi.sub_apply, Pi.add_apply, chi, Pi.single_apply] at hu ⊢
                    simp [huv]; rw [abs_of_pos hu, abs_of_nonneg (by omega)]; omega
                  have hnn : 0 ≤ ∑ w, |(y - chi u + chi v) w - x w| :=
                    Finset.sum_nonneg (fun w _ => abs_nonneg _)
                  have := ih _ (by omega) _ hy' rfl
                  linarith
              intro y hy
              exact key _ y hy rfl
            have hexcadd : ∀ (B : Finset (V → ℤ)) (ω : (V → ℤ) → ℝ) (q : V → ℝ), SatisfiesEXC B ω →
                SatisfiesEXC B (fun y => ω y + pairing q (toReal y)) := by
              intro B ω q hω x hx y hy u hu
              obtain ⟨v, hv, h1, h2, h3⟩ := hω x hx y hy u hu
              refine ⟨v, hv, h1, h2, ?_⟩
              have := hpex q x y (SteinitzExchange.Duality.chi u) (SteinitzExchange.Duality.chi v)
              simp only
              linarith
            have hexcsub : ∀ (B : Finset (V → ℤ)) (ω : (V → ℤ) → ℝ) (q : V → ℝ), SatisfiesEXC B ω →
                SatisfiesEXC B (fun y => ω y - pairing q (toReal y)) := by
              intro B ω q hω x hx y hy u hu
              obtain ⟨v, hv, h1, h2, h3⟩ := hω x hx y hy u hu
              refine ⟨v, hv, h1, h2, ?_⟩
              have := hpex q x y (SteinitzExchange.Duality.chi u) (SteinitzExchange.Duality.chi v)
              simp only
              linarith
            have hpchi : ∀ (a : V → ℝ) (x : V → ℤ) (u v : V),
                pairing a (toReal (x - chi u + chi v)) = pairing a (toReal x) - a u + a v := by
              intro a x u v
              unfold pairing toReal
              have e : ∀ w, a w * (((x - chi u + chi v) w : ℤ) : ℝ) =
                  a w * (x w : ℝ) - (if w = u then a w else 0) + (if w = v then a w else 0) := by
                intro w
                simp only [Pi.add_apply, Pi.sub_apply, chi, Pi.single_apply]
                split_ifs <;> push_cast <;> ring
              simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
                Finset.mem_univ, if_true]
            have htri : ∀ (B : Finset (V → ℤ)) (ω : (V → ℤ) → ℝ), SatisfiesEXC B ω → ∀ xs ∈ B,
                ∀ u v w : V, xs - chi u + chi v ∈ B → xs - chi v + chi w ∈ B →
                xs - chi u + chi w ∈ B ∧
                ω (xs - chi u + chi v) + ω (xs - chi v + chi w) ≤ ω xs + ω (xs - chi u + chi w) := by
              intro B ω hω xs hxs u v w h1 h2
              by_cases huv : u = v
              · subst huv
                have e : xs - chi u + chi u = xs := by abel
                rw [e]
                exact ⟨h2, le_refl _⟩
              by_cases hvw : v = w
              · subst hvw
                have e : xs - chi v + chi v = xs := by abel
                rw [e]
                exact ⟨h1, by linarith⟩
              have hcoord : ∀ t, ((xs - chi u + chi v) - (xs - chi v + chi w)) t =
                  -(if t = u then 1 else 0) + 2 * (if t = v then 1 else 0) - (if t = w then 1 else 0) := by
                intro t
                simp only [Pi.add_apply, Pi.sub_apply, chi, Pi.single_apply]
                ring
              have hpos : 0 < ((xs - chi u + chi v) - (xs - chi v + chi w)) v := by
                rw [hcoord]
                have : v ≠ u := Ne.symm huv
                simp [this, hvw]
              obtain ⟨v', hv', hx', hy', hineq⟩ := hω _ h1 _ h2 v hpos
              rw [hcoord] at hv'
              have hv'uw : v' = u ∨ v' = w := by
                by_contra hc
                push_neg at hc
                simp only [hc.1, hc.2, if_false] at hv'
                split_ifs at hv' <;> omega
              rcases hv'uw with rfl | rfl
              · have e1 : xs - chi v' + chi v - chi v + chi v' = xs := by abel
                have e2 : xs - chi v + chi w + chi v - chi v' = xs - chi v' + chi w := by abel
                rw [e1, e2] at hineq
                rw [e2] at hy'
                exact ⟨hy', hineq⟩
              · have e1 : xs - chi u + chi v - chi v + chi v' = xs - chi u + chi v' := by abel
                have e2 : xs - chi v + chi v' + chi v - chi v' = xs := by abel
                rw [e1, e2] at hineq
                rw [e1] at hx'
                exact ⟨hx', by linarith⟩
            have hsupp : ∀ (B : Finset (V → ℤ)) (ω : (V → ℤ) → ℝ), SatisfiesEXC B ω → ∀ xs ∈ B,
                ∃ a : V → ℝ, ∀ x ∈ B, ω x - pairing a (toReal x) ≤ ω xs - pairing a (toReal xs) := by
              intro B ω hω xs hxs
              have hself : ∀ u : V, xs - chi u + chi u = xs := fun u => by abel
              let S : V → Finset V := fun v => Finset.univ.filter (fun u => xs - chi u + chi v ∈ B)
              have hSne : ∀ v, (S v).Nonempty := fun v => ⟨v, by simp [S, hself, hxs]⟩
              let a : V → ℝ := fun v => (S v).sup' (hSne v) (fun u => ω (xs - chi u + chi v) - ω xs)
              refine ⟨a, ?_⟩
              refine hlocglob B _ (hexcsub B ω a hω) xs hxs ?_
              intro u v huv
              beta_reduce
              rw [hpchi]
              obtain ⟨t, ht, hta⟩ := Finset.exists_mem_eq_sup' (hSne u)
                (fun t => ω (xs - chi t + chi u) - ω xs)
              have htB : xs - chi t + chi u ∈ B := (Finset.mem_filter.mp ht).2
              obtain ⟨hB', hi⟩ := htri B ω hω xs hxs t u v htB huv
              have h3 : ω (xs - chi t + chi v) - ω xs ≤ a v :=
                Finset.le_sup' (fun t => ω (xs - chi t + chi v) - ω xs) (by simp [S, hB'])
              have hau : a u = ω (xs - chi t + chi u) - ω xs := hta
              linarith
            have hR : ∀ (p : V → ℝ) (S : ℝ),
                (∀ p₁ : V → ℝ, concaveConj B₁ ω₁ p₁ + concaveConj B₂ ω₂ (p - p₁) ≤ S) →
                concaveConj (B₁ ∩ B₂) (fun x => ω₁ x + ω₂ x) p ≤ S := by
              intro p S hS
              set ζ : (V → ℤ) → ℝ := fun y => -(ω₂ y - pairing p (toReal y) + S) with hζdef
              have hζ : SatisfiesEXC B₂ (fun x => -ζ x) := by
                intro x hx y hy u hu
                obtain ⟨v, hv, h1, h2, h3⟩ := hω₂ x hx y hy u hu
                refine ⟨v, hv, h1, h2, ?_⟩
                have := hpex p x y (chi u) (chi v)
                simp only [hζdef, neg_neg]
                linarith
              have hB₂ne : Nonempty (B₂ : Set (V → ℤ)) := by
                obtain ⟨x, hx⟩ := hB₂.1
                exact ⟨⟨x, hx⟩⟩
              have hcz : ∀ p₁, concaveConj B₁ ω₁ p₁ ≤ convexConj B₂ ζ p₁ := by
                intro p₁
                obtain ⟨⟨y, hy⟩, hyeq⟩ := exists_eq_ciInf_of_finite (ι := (B₂ : Set (V → ℤ)))
                  (f := fun x : (B₂ : Set (V → ℤ)) => pairing (p - p₁) (toReal (x : V → ℤ)) - ω₂ x)
                have h1 : concaveConj B₂ ω₂ (p - p₁) = pairing (p - p₁) (toReal y) - ω₂ y := by
                  unfold concaveConj; exact hyeq.symm
                have h2 : pairing p₁ (toReal y) - ζ y ≤ convexConj B₂ ζ p₁ := by
                  unfold convexConj
                  exact le_ciSup (f := fun x : (B₂ : Set (V → ℤ)) => pairing p₁ (toReal (x : V → ℤ)) - ζ x)
                    (Set.finite_range _).bddAbove (⟨y, hy⟩ : (B₂ : Set (V → ℤ)))
                have h3 := hS p₁
                rw [hpsub] at h1
                simp only [hζdef] at h2
                linarith
              obtain ⟨β, xs, hxs, hβ⟩ := (DS ω₁ ζ hω₁ hζ hcz).1
              have hxs' := Finset.mem_inter.mp hxs
              obtain ⟨a, ha⟩ := hsupp B₁ ω₁ hω₁ xs hxs'.1
              obtain ⟨b, hb⟩ := hsupp B₂ ω₂ hω₂ xs hxs'.2
              have e1 := (hβ a).1
              have e2 := (hβ (p - b)).2
              have f1 : pairing a (toReal xs) - ω₁ xs ≤ concaveConj B₁ ω₁ a :=
                hge B₁ ω₁ a _ ⟨xs, hxs'.1⟩ (fun x hx => by have := ha x hx; linarith)
              have f2 : convexConj B₂ ζ (p - b) ≤ ω₂ xs - pairing b (toReal xs) + S := by
                unfold convexConj
                apply ciSup_le
                rintro ⟨y, hy⟩
                have := hb y hy
                simp only [hζdef]
                rw [hpsub]
                linarith
              have f3 := hle (B₁ ∩ B₂) (fun x => ω₁ x + ω₂ x) p xs hxs
              rw [hpsub] at e2
              linarith
            refine ⟨fun p => ?_, fun hi₁ hi₂ p => ?_⟩
            · unfold realConjConv
              apply le_antisymm
              · by_contra hlt
                push_neg at hlt
                obtain ⟨S, hS1, hS2⟩ := EReal.lt_iff_exists_real_btwn.mp hlt
                have hcS : concaveConj (B₁ ∩ B₂) (fun x => ω₁ x + ω₂ x) p ≤ S := hR p S (fun p₁ => by
                  have h : ((concaveConj B₁ ω₁ p₁ + concaveConj B₂ ω₂ (p - p₁) : ℝ) : EReal) ≤
                      ⨆ (p₁ : V → ℝ) (p₂ : V → ℝ) (_ : p₁ + p₂ = p),
                        ((concaveConj B₁ ω₁ p₁ + concaveConj B₂ ω₂ p₂ : ℝ) : EReal) :=
                    le_iSup₂_of_le p₁ (p - p₁) (le_iSup_of_le (add_sub_cancel p₁ p) le_rfl)
                  exact EReal.coe_le_coe_iff.mp (h.trans hS1.le))
                exact absurd (EReal.coe_lt_coe_iff.mp hS2) (not_lt.mpr hcS)
              · refine iSup_le fun p₁ => iSup_le fun p₂ => iSup_le fun hp => ?_
                rw [← hp]
                exact EReal.coe_le_coe_iff.mpr (hweak p₁ p₂)
            · unfold intConjConv
              apply le_antisymm
              · set c := concaveConj (B₁ ∩ B₂) (fun x => ω₁ x + ω₂ x) (toReal p) with hc
                obtain ⟨xs, hxs, hxmin⟩ := Finset.exists_min_image (B₁ ∩ B₂)
                  (fun x => pairing (toReal p) (toReal x) - (ω₁ x + ω₂ x)) hne
                have hxs' := Finset.mem_inter.mp hxs
                have hcx : c = pairing (toReal p) (toReal xs) - (ω₁ xs + ω₂ xs) :=
                  le_antisymm (hle _ _ _ xs hxs) (hge _ _ _ _ hne hxmin)
                set n : ℕ := Fintype.card V with hn
                set t : ℝ := 1 / ((n : ℝ) + 1) with ht
                have htpos : 0 < t := by positivity
                have htd : t * ((n : ℝ) + 1) = 1 := by rw [ht]; field_simp
                set ε : ℝ := t / 2 with hε
                have hεpos : 0 < ε := by positivity
                obtain ⟨p₁, hp₁⟩ : ∃ p₁ : V → ℝ,
                    c - ε < concaveConj B₁ ω₁ p₁ + concaveConj B₂ ω₂ (toReal p - p₁) := by
                  by_contra h
                  push_neg at h
                  have := hR (toReal p) (c - ε) h
                  linarith
                have g1 : ∀ x ∈ B₁, ω₁ x - pairing p₁ (toReal x) < ω₁ xs - pairing p₁ (toReal xs) + ε := by
                  intro x hx
                  have a1 := hle B₁ ω₁ p₁ x hx
                  have a2 := hle B₂ ω₂ (toReal p - p₁) xs hxs'.2
                  rw [hpsub] at a2
                  linarith
                have g2 : ∀ y ∈ B₂, ω₂ y - pairing (toReal p - p₁) (toReal y) <
                    ω₂ xs - pairing (toReal p - p₁) (toReal xs) + ε := by
                  intro y hy
                  have a1 := hle B₁ ω₁ p₁ xs hxs'.1
                  have a2 := hle B₂ ω₂ (toReal p - p₁) y hy
                  have a3 : pairing (toReal p - p₁) (toReal xs) =
                      pairing (toReal p) (toReal xs) - pairing p₁ (toReal xs) := hpsub _ _ _
                  linarith
                -- pigeonhole choice of the rounding shift
                have hpair2 : ∀ (r : ℝ) (j j' : ℕ), j < j' → j' ≤ n →
                    Int.fract (r + j * t) < ε → Int.fract (r + j' * t) < ε → False := by
                  intro r j j' hjj hj' h1 h2
                  have f1 := Int.fract_nonneg (r + j * t)
                  have f2 := Int.fract_nonneg (r + j' * t)
                  unfold Int.fract at f1 f2 h1 h2
                  have hd1 : (1 : ℝ) ≤ (j' : ℝ) - j := by
                    have : j + 1 ≤ j' := hjj
                    have : ((j + 1 : ℕ) : ℝ) ≤ (j' : ℝ) := by exact_mod_cast this
                    push_cast at this
                    linarith
                  have hd2 : (j' : ℝ) - j ≤ n := by
                    have : ((j' : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hj'
                    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
                    linarith
                  have m1 : t ≤ ((j' : ℝ) - j) * t := by nlinarith
                  have m2 : ((j' : ℝ) - j) * t ≤ n * t := by nlinarith
                  have m3 : (n : ℝ) * t = 1 - t := by linarith
                  have lo : (0 : ℝ) < ((⌊r + j' * t⌋ - ⌊r + j * t⌋ : ℤ) : ℝ) := by
                    push_cast; nlinarith
                  have hi : ((⌊r + j' * t⌋ - ⌊r + j * t⌋ : ℤ) : ℝ) < 1 := by
                    push_cast; nlinarith
                  have lo' := Int.cast_pos.mp lo
                  have hi' : (⌊r + j' * t⌋ - ⌊r + j * t⌋ : ℤ) < 1 := by exact_mod_cast hi
                  omega
                obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, ∀ v, ε ≤ Int.fract (p₁ v + θ) := by
                  by_contra h
                  push_neg at h
                  choose f hf using fun j : Fin (n + 1) => h ((j : ℕ) * t)
                  have hcard : Fintype.card V < Fintype.card (Fin (n + 1)) := by simp [hn]
                  obtain ⟨j, j', hjj, hfj⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
                  have h1 := hf j
                  have h2 := hf j'
                  rw [hfj] at h1
                  rcases lt_or_gt_of_ne (Fin.val_injective.ne hjj) with hl | hl
                  · exact hpair2 (p₁ (f j')) j j' hl (Nat.lt_succ_iff.mp j'.2) h1 h2
                  · exact hpair2 (p₁ (f j')) j' j hl (Nat.lt_succ_iff.mp j.2) h2 h1
                set Q : V → ℤ := fun v => ⌊p₁ v + θ⌋ with hQ
                have hround : ∀ u v : V, ∀ k : ℤ, (k : ℝ) < p₁ v - p₁ u + ε → k ≤ Q v - Q u := by
                  intro u v k hk
                  rw [le_sub_iff_add_le]
                  simp only [hQ]
                  rw [Int.le_floor]
                  push_cast
                  have := hθ u
                  unfold Int.fract at this
                  linarith
                have hTQ : ∀ v, toReal Q v = (Q v : ℝ) := fun v => rfl
                have hTp : ∀ v, toReal p v = (p v : ℝ) := fun v => rfl
                have glob1 : ∀ x ∈ B₁, ω₁ x - pairing (toReal Q) (toReal x) ≤
                    ω₁ xs - pairing (toReal Q) (toReal xs) := by
                  refine hlocglob B₁ _ (hexcsub B₁ ω₁ (toReal Q) hω₁) xs hxs'.1 ?_
                  intro u v huv
                  beta_reduce
                  rw [hpchi]
                  have a1 := g1 _ huv
                  rw [hpchi] at a1
                  obtain ⟨k₁, hk₁⟩ := hi₁ _ huv
                  obtain ⟨k₀, hk₀⟩ := hi₁ _ hxs'.1
                  have := hround u v (k₁ - k₀) (by push_cast; linarith)
                  have : ((k₁ - k₀ : ℤ) : ℝ) ≤ ((Q v - Q u : ℤ) : ℝ) := by exact_mod_cast this
                  push_cast at this
                  rw [hTQ, hTQ]
                  linarith
                have glob2 : ∀ y ∈ B₂, ω₂ y - pairing (toReal p - toReal Q) (toReal y) ≤
                    ω₂ xs - pairing (toReal p - toReal Q) (toReal xs) := by
                  refine hlocglob B₂ _ (hexcsub B₂ ω₂ (toReal p - toReal Q) hω₂) xs hxs'.2 ?_
                  intro u v huv
                  beta_reduce
                  rw [hpchi]
                  have a1 := g2 _ huv
                  rw [hpchi] at a1
                  simp only [Pi.sub_apply] at a1 ⊢
                  obtain ⟨k₁, hk₁⟩ := hi₂ _ huv
                  obtain ⟨k₀, hk₀⟩ := hi₂ _ hxs'.2
                  rw [hTp, hTp] at a1 ⊢
                  have := hround v u (k₁ - k₀ + p u - p v) (by push_cast; linarith)
                  have : ((k₁ - k₀ + p u - p v : ℤ) : ℝ) ≤ ((Q u - Q v : ℤ) : ℝ) := by exact_mod_cast this
                  push_cast at this
                  rw [hTQ, hTQ]
                  linarith
                have eQ : toReal (p - Q) = toReal p - toReal Q := by
                  funext v; simp [toReal]
                have b1 : pairing (toReal Q) (toReal xs) - ω₁ xs ≤ concaveConj B₁ ω₁ (toReal Q) :=
                  hge B₁ ω₁ _ _ ⟨xs, hxs'.1⟩ (fun x hx => by have := glob1 x hx; linarith)
                have b2 : pairing (toReal p - toReal Q) (toReal xs) - ω₂ xs ≤
                    concaveConj B₂ ω₂ (toReal (p - Q)) := by
                  rw [eQ]
                  exact hge B₂ ω₂ _ _ ⟨xs, hxs'.2⟩ (fun x hx => by have := glob2 x hx; linarith)
                have b3 : c ≤ concaveConj B₁ ω₁ (toReal Q) + concaveConj B₂ ω₂ (toReal (p - Q)) := by
                  rw [hpsub] at b2
                  linarith
                refine le_iSup₂_of_le Q (p - Q) (le_iSup_of_le (add_sub_cancel Q p) ?_)
                exact EReal.coe_le_coe_iff.mpr b3
              · refine iSup_le fun p₁ => iSup_le fun p₂ => iSup_le fun hp => ?_
                have : toReal p = toReal p₁ + toReal p₂ := by
                  rw [← hp]; funext v; simp [toReal]
                rw [this]
                exact EReal.coe_le_coe_iff.mpr (hweak _ _)
