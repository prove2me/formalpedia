-- Prove2me | solution 1 for SteinitzExchange.Duality.Supplement.dual_separation
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:22:42.726112+00:00
-- url     : https://prove2.me/submissions/c53f2f21-dfd9-4cd6-b53d-2067a9ebba26

import Mathlib
import Definitions.hex_07.hex_19.Def_SteinitzExchange_Duality_IntegralBaseSet
import Definitions.hex_66.hex_ca.Def_SteinitzExchange_Duality_Exchange
import Definitions.hex_c8.hex_dd.Def_SteinitzExchange_Duality_Conjugate

open SteinitzExchange
open SteinitzExchange.Duality

/-- Murota 1996, p. 300, Theorem 6.9 (Dual Separation Theorem). Let `B₁, B₂ ⊆ ℤ^V` be finite
integral base sets and `ω : B₁ → ℝ`, `ζ : B₂ → ℝ` such that `ω` and `−ζ` satisfy (EXC). If
`ω°(p) ≤ ζ•(p)` for all `p ∈ ℝ^V`, there exist `β* ∈ ℝ` and `x* ∈ B₁ ∩ B₂` with
`ω°(p) ≤ β* + ⟨p, x*⟩ ≤ ζ•(p)` for all `p ∈ ℝ^V`. Moreover, if `ω` and `ζ` are integer-valued,
there exists such a `β*` in `ℤ`. -/
theorem solution {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (B₁ B₂ : Finset (V → ℤ)) (hB₁ : IsIntegralBaseSet B₁) (hB₂ : IsIntegralBaseSet B₂)
    (ω ζ : (V → ℤ) → ℝ) (hω : SatisfiesEXC B₁ ω) (hζ : SatisfiesEXC B₂ (fun x => -ζ x))
    (hle : ∀ p : V → ℝ, concaveConj B₁ ω p ≤ convexConj B₂ ζ p) :
    (∃ β : ℝ, ∃ xs ∈ B₁ ∩ B₂, ∀ p : V → ℝ,
      concaveConj B₁ ω p ≤ β + pairing p (toReal xs) ∧
        β + pairing p (toReal xs) ≤ convexConj B₂ ζ p) ∧
    ((∀ x ∈ B₁, ∃ k : ℤ, ω x = k) → (∀ x ∈ B₂, ∃ k : ℤ, ζ x = k) →
      ∃ β : ℤ, ∃ xs ∈ B₁ ∩ B₂, ∀ p : V → ℝ,
        concaveConj B₁ ω p ≤ (β : ℝ) + pairing p (toReal xs) ∧
          (β : ℝ) + pairing p (toReal xs) ≤ convexConj B₂ ζ p) := by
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
