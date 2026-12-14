-- Prove2me | solution 1 for AsymSpecConn.lemma_3_7
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-14T00:51:51.212192+00:00
-- url     : https://prove2.me/submissions/c037bee8-82d1-4cd5-a710-0c26f8c4de78

import Mathlib

set_option autoImplicit false

open Module in
theorem w14_AsymSpecConn_lemma_3_7_core (F : Type*) [Field F] (G : Type*) [Group G] [Fintype G]
    (V : Type*) [AddCommGroup V] [Module F V] [FiniteDimensional F V] (ρ : Representation F G V)
    (hρ : ρ.IsIrreducible) (W U : Submodule F V) :
    finrank F V * ∑ g : G, finrank F ↥(U ⊓ W.map (ρ g)) ≤
      finrank F U * (Fintype.card G * finrank F W) := by
  classical
  set f : Submodule F V → ℕ := fun X => ∑ g : G, finrank F ↥(X ⊓ W.map (ρ g)) with hfdef
  have hmul : ∀ g h : G, ∀ v : V, ρ g (ρ h v) = ρ (g * h) v := by
    intro g h v; rw [map_mul]; rfl
  let e : G → (V ≃ₗ[F] V) := fun h => LinearEquiv.ofLinearMap (ρ h) (ρ h⁻¹)
    (by ext v; simp [hmul]) (by ext v; simp [hmul])
  have he : ∀ h, ((e h : V ≃ₗ[F] V) : V →ₗ[F] V) = ρ h := fun h => rfl
  have hdim : ∀ (h : G) (X : Submodule F V), finrank F ↥(X.map (ρ h)) = finrank F X := by
    intro h X; rw [← he h]; exact LinearEquiv.finrank_map_eq (e h) X
  have hmapmap : ∀ (g h : G) (X : Submodule F V), (X.map (ρ h)).map (ρ g) = X.map (ρ (g * h)) := by
    intro g h X
    rw [← Submodule.map_comp, show (ρ g).comp (ρ h) = ρ (g * h) from by rw [map_mul]; rfl]
  have hinv : ∀ (h : G) (X : Submodule F V), f (X.map (ρ h)) = f X := by
    intro h X
    simp only [hfdef]
    rw [← Equiv.sum_comp (Equiv.mulLeft h)]
    apply Finset.sum_congr rfl
    intro g _
    have : X.map (ρ h) ⊓ W.map (ρ ((Equiv.mulLeft h) g)) = (X ⊓ W.map (ρ g)).map (ρ h) := by
      rw [Submodule.map_inf _ (by rw [← he h]; exact (e h).injective), hmapmap]
      rfl
    rw [this, hdim]
  have hsup : ∀ X Y : Submodule F V, f X + f Y ≤ f (X ⊔ Y) + f (X ⊓ Y) := by
    intro X Y
    simp only [hfdef]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro g _
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (X ⊓ W.map (ρ g)) (Y ⊓ W.map (ρ g))
    have h2 : (X ⊓ W.map (ρ g)) ⊓ (Y ⊓ W.map (ρ g)) = (X ⊓ Y) ⊓ W.map (ρ g) :=
      (inf_inf_distrib_right X Y _).symm
    have h3 : (X ⊓ W.map (ρ g)) ⊔ (Y ⊓ W.map (ρ g)) ≤ (X ⊔ Y) ⊓ W.map (ρ g) :=
      le_inf (sup_le_sup inf_le_left inf_le_left) (sup_le inf_le_right inf_le_right)
    have h4 := Submodule.finrank_mono h3
    rw [h2] at h1
    omega
  have hbot : f ⊥ = 0 := by simp [hfdef]
  have htop : f ⊤ = Fintype.card G * finrank F W := by
    have h0 : ∀ g : G, finrank F ↥((⊤ : Submodule F V) ⊓ W.map (ρ g)) = finrank F W := fun g => by
      rw [top_inf_eq, hdim]
    show ∑ g : G, finrank F ↥((⊤ : Submodule F V) ⊓ W.map (ρ g)) = _
    rw [Finset.sum_congr rfl (fun g _ => h0 g)]
    simp
  have hfle : ∀ X, f X ≤ Fintype.card G * finrank F V := by
    intro X
    simp only [hfdef]
    calc _ ≤ ∑ _g : G, finrank F V := Finset.sum_le_sum (fun g _ => Submodule.finrank_le _)
      _ = _ := by simp
  by_cases hU : U = ⊥
  · subst hU; rw [show (∑ g : G, finrank F ↥((⊥ : Submodule F V) ⊓ W.map (ρ g))) = f ⊥ from rfl, hbot]; simp
  -- maximiser of the ratio
  let P : Set (ℕ × ℕ) := {p | ∃ X : Submodule F V, X ≠ ⊥ ∧ p = (f X, finrank F X)}
  have hPfin : P.Finite := by
    apply Set.Finite.subset
      ((Finset.range (Fintype.card G * finrank F V + 1)) ×ˢ (Finset.range (finrank F V + 1))).finite_toSet
    rintro p ⟨X, _, rfl⟩
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le (hfle X), Nat.lt_succ_of_le (Submodule.finrank_le X)⟩
  have hPne : P.Nonempty := ⟨_, U, hU, rfl⟩
  obtain ⟨p0, ⟨U0, hU0, rfl⟩, hmax⟩ := Set.exists_max_image P (fun p => (p.1 : ℚ) / p.2) hPfin hPne
  have hpos : ∀ X : Submodule F V, X ≠ ⊥ → 0 < finrank F X := by
    intro X hX
    rcases Nat.eq_zero_or_pos (finrank F X) with h | h
    · exact absurd (Submodule.finrank_eq_zero.mp h) hX
    · exact h
  have hb0 := hpos U0 hU0
  have hB : ∀ X : Submodule F V, f X * finrank F U0 ≤ f U0 * finrank F X := by
    intro X
    by_cases hX : X = ⊥
    · subst hX; simp [hbot]
    · have h := hmax _ ⟨X, hX, rfl⟩
      simp only at h
      have hx := hpos X hX
      rw [div_le_div_iff₀ (by exact_mod_cast hx) (by exact_mod_cast hb0)] at h
      exact_mod_cast h
  let M : Submodule F V → Prop := fun X => f X * finrank F U0 = f U0 * finrank F X
  have hMsup : ∀ X, M X → ∀ Y, M Y → M (X ⊔ Y) := by
    intro X hX Y hY
    simp only [M] at hX hY ⊢
    have h1 := Nat.mul_le_mul_right (finrank F U0) (hsup X Y)
    have h2 := Submodule.finrank_sup_add_finrank_inf_eq X Y
    have h3 : f U0 * (finrank F ↥(X ⊔ Y) + finrank F ↥(X ⊓ Y)) = f U0 * (finrank F X + finrank F Y) := by
      rw [h2]
    have h4 := hB (X ⊓ Y)
    have h5 := hB (X ⊔ Y)
    apply le_antisymm h5
    nlinarith
  have hMT : M (⨆ g : G, U0.map (ρ g)) := by
    rw [← Finset.sup_univ_eq_iSup]
    apply Finset.sup_induction
    · simp [M, hbot]
    · exact hMsup
    · intro g _
      simp only [M]
      rw [hinv, hdim]
  have hTinv : ∀ (h : G) ⦃v : V⦄, v ∈ (⨆ g : G, U0.map (ρ g)) → ρ h v ∈ (⨆ g : G, U0.map (ρ g)) := by
    intro h v hv
    have h1 : (⨆ g : G, U0.map (ρ g)).map (ρ h) ≤ ⨆ g : G, U0.map (ρ g) := by
      rw [Submodule.map_iSup]
      apply iSup_le
      intro g
      rw [hmapmap]
      exact le_iSup (fun g : G => U0.map (ρ g)) (h * g)
    exact h1 (Submodule.mem_map_of_mem hv)
  have hU0T : U0 ≤ ⨆ g : G, U0.map (ρ g) := by
    have h1 := le_iSup (fun g : G => U0.map (ρ g)) 1
    simpa [Module.End.one_eq_id] using h1
  have hTtop : (⨆ g : G, U0.map (ρ g)) = ⊤ := by
    haveI := hρ
    rcases eq_bot_or_eq_top (⟨_, hTinv⟩ : Subrepresentation ρ) with h | h
    · have h' := congrArg Subrepresentation.toSubmodule h
      have h'' : (⨆ g : G, U0.map (ρ g)) = ⊥ := h'
      rw [h''] at hU0T
      exact absurd (le_bot_iff.mp hU0T) hU0
    · exact congrArg Subrepresentation.toSubmodule h
  rw [hTtop] at hMT
  simp only [M, htop, finrank_top] at hMT
  have hBU := hB U
  apply Nat.le_of_mul_le_mul_right _ hb0
  calc finrank F V * f U * finrank F U0 = finrank F V * (f U * finrank F U0) := by ring
    _ ≤ finrank F V * (f U0 * finrank F U) := Nat.mul_le_mul_left _ hBU
    _ = finrank F U * (Fintype.card G * finrank F W) * finrank F U0 := by
      rw [show finrank F V * (f U0 * finrank F U) = (f U0 * finrank F V) * finrank F U by ring, ← hMT]
      ring

open Module in
theorem w14_AsymSpecConn_lemma_3_7_step (F : Type*) [Field F] (G : Type*) [Group G] [Fintype G]
    (V : Type*) [AddCommGroup V] [Module F V] [FiniteDimensional F V] (ρ : Representation F G V)
    (hρ : ρ.IsIrreducible) (W : Submodule F V) (k : ℕ) :
    ∃ g : Fin k → G, (finrank F ↥(⨅ j, W.map (ρ (g j))) : ℝ) ≤
      (finrank F V : ℝ) * ((finrank F W : ℝ) / (finrank F V : ℝ)) ^ k := by
  induction k with
  | zero =>
    refine ⟨Fin.elim0, ?_⟩
    rw [pow_zero, mul_one]
    exact_mod_cast Submodule.finrank_le _
  | succ k ih =>
    obtain ⟨g, hg⟩ := ih
    set U : Submodule F V := ⨅ j, W.map (ρ (g j)) with hUdef
    have core := w14_AsymSpecConn_lemma_3_7_core F G V ρ hρ W U
    have hex : ∃ g0 : G, finrank F V * finrank F ↥(U ⊓ W.map (ρ g0)) ≤ finrank F U * finrank F W := by
      by_contra hcon
      push_neg at hcon
      have hlt := Finset.sum_lt_sum_of_nonempty (s := (Finset.univ : Finset G))
        Finset.univ_nonempty (fun g _ => hcon g)
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Finset.mul_sum] at hlt
      nlinarith
    obtain ⟨g0, hg0⟩ := hex
    refine ⟨Fin.cons g0 g, ?_⟩
    have heq : (⨅ j, W.map (ρ ((Fin.cons g0 g : Fin (k + 1) → G) j))) = U ⊓ W.map (ρ g0) := by
      apply le_antisymm
      · refine le_inf (le_iInf fun j => ?_) ?_
        · have := iInf_le (fun j => W.map (ρ ((Fin.cons g0 g : Fin (k + 1) → G) j))) j.succ
          simpa using this
        · have := iInf_le (fun j => W.map (ρ ((Fin.cons g0 g : Fin (k + 1) → G) j))) 0
          simpa using this
      · refine le_iInf fun j => ?_
        refine Fin.cases ?_ (fun i => ?_) j
        · simpa using (inf_le_right : U ⊓ W.map (ρ g0) ≤ _)
        · simp only [Fin.cons_succ]
          exact inf_le_left.trans (iInf_le _ i)
    rw [heq]
    by_cases hn : finrank F V = 0
    · have h0 : finrank F ↥(U ⊓ W.map (ρ g0)) = 0 := by
        have := Submodule.finrank_le (U ⊓ W.map (ρ g0)); omega
      simp [h0, hn]
    have hnpos : (0 : ℝ) < finrank F V := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hg0' : (finrank F V : ℝ) * finrank F ↥(U ⊓ W.map (ρ g0)) ≤ finrank F U * finrank F W := by
      exact_mod_cast hg0
    have hw : (0 : ℝ) ≤ (finrank F W : ℝ) / finrank F V := by positivity
    calc (finrank F ↥(U ⊓ W.map (ρ g0)) : ℝ)
        ≤ finrank F U * ((finrank F W : ℝ) / finrank F V) := by
          rw [← mul_div_assoc, le_div_iff₀ hnpos]; linarith
      _ ≤ (finrank F V * ((finrank F W : ℝ) / finrank F V) ^ k) * ((finrank F W : ℝ) / finrank F V) :=
          mul_le_mul_of_nonneg_right hg hw
      _ = _ := by rw [pow_succ]; ring

theorem solution (F : Type*) [Field F] (G : Type*) [Group G] [Fintype G] (V : Type*)
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] (ρ : Representation F G V)
    (hρ : ρ.IsIrreducible) (W : Submodule F V) (hW : W ≠ ⊤) :
    ∃ (q : ℕ) (g : Fin q → G),
      (q : ℝ) ≤ (Module.finrank F V : ℝ) / ((Module.finrank F V : ℝ) - (Module.finrank F W : ℝ)) *
        (1 + Real.log (Module.finrank F V : ℝ)) ∧
      (⨅ j, W.map (ρ (g j))) = ⊥ := by
  have hlt : Module.finrank F W < Module.finrank F V := Submodule.finrank_lt hW
  set n : ℝ := (Module.finrank F V : ℝ) with hn
  set w : ℝ := (Module.finrank F W : ℝ) with hw
  have hwn : w < n := by
    show ((Module.finrank F W : ℕ) : ℝ) < ((Module.finrank F V : ℕ) : ℝ)
    exact_mod_cast hlt
  have hw0 : 0 ≤ w := by positivity
  have hn0 : 0 < n := by linarith
  have hn1 : 1 ≤ n := by
    have : 1 ≤ Module.finrank F V := by omega
    show (1 : ℝ) ≤ ((Module.finrank F V : ℕ) : ℝ)
    exact_mod_cast this
  have hlog : 0 ≤ Real.log n := Real.log_nonneg hn1
  set δ : ℝ := (n - w) / n with hδ
  have hδ0 : 0 < δ := div_pos (by linarith) hn0
  have hδ1 : δ ≤ 1 := by rw [hδ, div_le_one hn0]; linarith
  have hc : w / n = 1 - δ := by rw [hδ]; field_simp; ring
  set q : ℕ := ⌊Real.log n / δ⌋₊ + 1 with hq
  have hq1 : Real.log n / δ < q := by rw [hq]; push_cast; exact Nat.lt_floor_add_one _
  have hq2 : (q : ℝ) ≤ Real.log n / δ + 1 := by
    rw [hq]; push_cast
    have := Nat.floor_le (div_nonneg hlog hδ0.le)
    linarith
  obtain ⟨g, hg⟩ := w14_AsymSpecConn_lemma_3_7_step F G V ρ hρ W q
  refine ⟨q, g, ?_, ?_⟩
  · have h1 : n / (n - w) = 1 / δ := by rw [hδ]; field_simp
    rw [h1]
    have h2 : (1 : ℝ) ≤ 1 / δ := by rw [le_div_iff₀ hδ0]; linarith
    calc (q : ℝ) ≤ Real.log n / δ + 1 := hq2
      _ ≤ Real.log n / δ + 1 / δ := by linarith
      _ = 1 / δ * (1 + Real.log n) := by ring
  · rw [← Submodule.finrank_eq_zero]
    have hpow : (w / n) ^ q ≤ Real.exp (-(δ * q)) := by
      rw [hc]
      have h1 : 1 - δ ≤ Real.exp (-δ) := by have := Real.add_one_le_exp (-δ); linarith
      calc (1 - δ) ^ q ≤ (Real.exp (-δ)) ^ q := pow_le_pow_left₀ (by linarith) h1 q
        _ = Real.exp (-(δ * q)) := by rw [← Real.exp_nat_mul]; congr 1; ring
    have hlt1 : n * Real.exp (-(δ * q)) < 1 := by
      have h2 : Real.log n < δ * q := by
        rw [div_lt_iff₀ hδ0] at hq1; linarith
      have h4 : Real.exp (Real.log n + -(δ * q)) < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith)
      rw [Real.exp_add, Real.exp_log hn0, Real.exp_zero] at h4
      exact h4
    have hfin : (Module.finrank F ↥(⨅ j, W.map (ρ (g j))) : ℝ) < 1 := by
      calc _ ≤ n * (w / n) ^ q := hg
        _ ≤ n * Real.exp (-(δ * q)) := mul_le_mul_of_nonneg_left hpow hn0.le
        _ < 1 := hlt1
    have : Module.finrank F ↥(⨅ j, W.map (ρ (g j))) < 1 := by exact_mod_cast hfin
    omega
