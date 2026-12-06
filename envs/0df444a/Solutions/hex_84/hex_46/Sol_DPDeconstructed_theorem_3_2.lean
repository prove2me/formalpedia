-- Prove2me | solution 1 for DPDeconstructed.theorem_3_2
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T17:06:18.844379+00:00
-- url     : https://prove2.me/submissions/021f6c1e-1b8e-4376-bd46-43c06c9be6e4

import Mathlib
import Definitions.hex_4c.hex_e9.Def_DPDeconstructed_PlanFactorization

open DPDeconstructed DynProg PlanFactorization

theorem p23_Mσ_W₁W₀ {X A : Type*} {D : DynProg X A} (P : PlanFactorization D)
    (σ : D.Policy) {v : X → ℝ} (hv : v ∈ D.𝒱) (x : X) :
    ((D.Mσ σ (P.W₁ (P.W₀ v)) x : ℝ) : EReal) = D.H x (σ.1 x) v :=
  P.factor v hv ⟨(x, σ.1 x), σ.2.1 x⟩

theorem p23_W₀_fixed {X A : Type*} {D : DynProg X A} (P : PlanFactorization D)
    (σ : D.Policy) {v : X → ℝ} (hv : D.IsSigmaValue σ v) :
    D.Mσ σ (P.W₁ (P.W₀ v)) = v ∧ P.W₀ v ∈ P.calG ∧ P.Sσ σ (P.W₀ v) = P.W₀ v := by
  have h : D.Mσ σ (P.W₁ (P.W₀ v)) = v := by
    funext x
    have := p23_Mσ_W₁W₀ P σ hv.1 x
    rw [← (show (v x : EReal) = D.H x (σ.1 x) v from hv.2 x)] at this
    exact_mod_cast this
  exact ⟨h, ⟨v, hv.1, rfl⟩, by simp only [PlanFactorization.Sσ, h]⟩

theorem p23_Mσ_sigmaValue {X A : Type*} {D : DynProg X A} (P : PlanFactorization D)
    (σ : D.Policy) {g : D.SA → ℝ} (hg : g ∈ P.calG) (hfix : P.Sσ σ g = g) :
    D.IsSigmaValue σ (D.Mσ σ (P.W₁ g)) := by
  obtain ⟨u, hu, rfl⟩ := hg
  obtain ⟨w, hw, hweq⟩ := σ.2.2 u hu
  have hvw : D.Mσ σ (P.W₁ (P.W₀ u)) = w := by
    funext x
    have := p23_Mσ_W₁W₀ P σ hu x
    rw [← hweq x] at this
    exact_mod_cast this
  have hfix' : P.W₀ w = P.W₀ u := by
    rw [← hvw]; exact hfix
  refine ⟨hvw ▸ hw, fun x => ?_⟩
  rw [hvw]
  have := p23_Mσ_W₁W₀ P σ hw x
  rw [hfix', hvw] at this
  exact this

/-- `M W₁ W₀ v = T v` on `𝒱`. -/
theorem t32_M_eq_T {X A : Type*} {D : DynProg X A} (P : PlanFactorization D)
    {v : X → ℝ} (hv : v ∈ D.𝒱) (x : X) : D.M (P.W₁ (P.W₀ v)) x = D.T v x := by
  unfold DynProg.M DynProg.T
  refine iSup_congr fun a => iSup_congr fun ha => ?_
  exact P.factor v hv ⟨(x, a), ha⟩

theorem t32_ggreedy_iff {X A : Type*} {D : DynProg X A} (P : PlanFactorization D)
    {v : X → ℝ} (hv : v ∈ D.𝒱) (σ : D.Policy) :
    P.IsGGreedy (P.W₀ v) σ ↔ D.IsGreedy v σ := by
  unfold IsGGreedy DynProg.IsGreedy DynProg.Tσ
  simp only [p23_Mσ_W₁W₀ P σ hv, t32_M_eq_T P hv]

theorem t32_vσ_spec {X A : Type*} {D : DynProg X A} (h22 : D.Assumption22) (σ : D.Policy) :
    D.IsSigmaValue σ (D.vσ σ) := by
  unfold DynProg.vσ
  rw [dif_pos (h22 σ)]
  exact (h22 σ).exists.choose_spec

theorem t32_vσ_unique {X A : Type*} {D : DynProg X A} (h22 : D.Assumption22) (σ : D.Policy)
    {v : X → ℝ} (hv : D.IsSigmaValue σ v) : v = D.vσ σ :=
  (h22 σ).unique hv (t32_vσ_spec h22 σ)

/-- Under Assumption 2.2 every fixed point of `S_σ` in `𝒢` is `W₀ v_σ`. -/
theorem t32_fixed_eq {X A : Type*} {D : DynProg X A} (P : PlanFactorization D)
    (h22 : D.Assumption22) (σ : D.Policy) {g : D.SA → ℝ} (hg : g ∈ P.calG)
    (hfix : P.Sσ σ g = g) : g = P.W₀ (D.vσ σ) := by
  have h1 := p23_Mσ_sigmaValue P σ hg hfix
  have h2 := t32_vσ_unique h22 σ h1
  rw [← hfix, PlanFactorization.Sσ, h2]

theorem t32_gσ_eq {X A : Type*} {D : DynProg X A} (P : PlanFactorization D)
    (h22 : D.Assumption22) (σ : D.Policy) : P.gσ σ = P.W₀ (D.vσ σ) := by
  obtain ⟨_, h2, h3⟩ := p23_W₀_fixed P σ (t32_vσ_spec h22 σ)
  have hex : ∃! g, g ∈ P.calG ∧ P.Sσ σ g = g :=
    ⟨_, ⟨h2, h3⟩, fun g' hg' => t32_fixed_eq P h22 σ hg'.1 hg'.2⟩
  unfold PlanFactorization.gσ
  rw [dif_pos hex]
  have hs := hex.exists.choose_spec
  exact t32_fixed_eq P h22 σ hs.1 hs.2

theorem t32_vσ_le {X A : Type*} {D : DynProg X A} (σ : D.Policy) (x : X) :
    ((D.vσ σ x : ℝ) : EReal) ≤ D.vstar x :=
  le_iSup (fun τ : D.Policy => ((D.vσ τ x : ℝ) : EReal)) σ

/-- Given a real fixed point `w ∈ 𝒱` of `T` equal to `v*`: optimal ⟺ `w`-greedy. -/
theorem t32_opt_iff {X A : Type*} {D : DynProg X A} (h22 : D.Assumption22)
    {w : X → ℝ} (hw𝒱 : w ∈ D.𝒱) (hw : ∀ x, (w x : EReal) = D.vstar x)
    (hT : ∀ x, D.T w x = (w x : EReal)) (σ : D.Policy) :
    D.IsOptimal σ ↔ D.IsGreedy w σ := by
  constructor
  · intro hopt x
    have hv : D.vσ σ = w := funext fun x => by
      have := hopt x; rw [← hw x] at this; exact_mod_cast this
    have := (t32_vσ_spec h22 σ).2 x
    rw [hv] at this
    rw [← this, hT x]
  · intro hg x
    have hs : D.IsSigmaValue σ w := ⟨hw𝒱, fun x => by rw [DynProg.Tσ]; exact (hg x).trans (hT x) |>.symm⟩
    rw [← t32_vσ_unique h22 σ hs, hw x]

theorem t32_gstar_eq {X A : Type*} {D : DynProg X A} (𝕍 : Set (X → ℝ))
    (h21 : D.Assumption21 𝕍) (h22 : D.Assumption22) (P : PlanFactorization D)
    (hW₀ : MonotoneOn P.W₀ D.𝒱) {w : X → ℝ} (hw𝕍 : w ∈ 𝕍)
    (hw : ∀ x, (w x : EReal) = D.vstar x) (hT : ∀ x, D.T w x = (w x : EReal)) :
    (∃ σ : D.Policy, D.IsOptimal σ) ∧ ∀ p, P.gstar p = (P.W₀ w p : EReal) := by
  have hw𝒱 := h21.1 hw𝕍
  obtain ⟨σ₀, hσ₀⟩ := h21.2.2 w hw𝕍
  have hopt := (t32_opt_iff h22 hw𝒱 hw hT σ₀).2 hσ₀
  have hv₀ : D.vσ σ₀ = w := funext fun x => by
    have := hopt x; rw [← hw x] at this; exact_mod_cast this
  refine ⟨⟨σ₀, hopt⟩, fun p => le_antisymm ?_ ?_⟩
  · refine iSup_le fun σ => ?_
    rw [t32_gσ_eq P h22 σ, EReal.coe_le_coe_iff]
    refine hW₀ (t32_vσ_spec h22 σ).1 hw𝒱 (fun x => ?_) p
    have := t32_vσ_le σ x
    rw [← hw x] at this
    exact_mod_cast this
  · have := le_iSup (fun σ : D.Policy => ((P.gσ σ p : ℝ) : EReal)) σ₀
    rw [t32_gσ_eq P h22 σ₀, hv₀] at this
    exact this

theorem solution {X A : Type*} [Nonempty X] (D : DynProg X A) (𝕍 : Set (X → ℝ))
    (h21 : D.Assumption21 𝕍) (h22 : D.Assumption22) (P : PlanFactorization D)
    (hW₀ : MonotoneOn P.W₀ D.𝒱) (hW₁ : MonotoneOn P.W₁ P.calG) :
    ((∃ g ∈ P.bbG 𝕍, (∀ p, (g p : EReal) = P.gstar p) ∧ P.S g = g) ↔
        ∃ w ∈ 𝕍, (∀ x, (w x : EReal) = D.vstar x) ∧ ∀ x, D.T w x = (w x : EReal)) ∧
      ∀ g ∈ P.bbG 𝕍, (∀ p, (g p : EReal) = P.gstar p) → P.S g = g →
        ∀ w ∈ 𝕍, (∀ x, (w x : EReal) = D.vstar x) → (∀ x, D.T w x = (w x : EReal)) →
          (∀ p, P.gstar p = (P.W₀ w p : EReal)) ∧ (∃ σ : D.Policy, D.IsOptimal σ) ∧
            ∀ σ : D.Policy,
              (D.IsOptimal σ ↔ P.IsGGreedy g σ) ∧ (P.IsGGreedy g σ ↔ D.IsVStarGreedy σ) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨g, ⟨u, hu, rfl⟩, hg, hS⟩
    have hu𝒱 := h21.1 hu
    obtain ⟨σ, hσ⟩ := h21.2.2 u hu
    have hgg := (t32_ggreedy_iff P hu𝒱 σ).2 hσ
    have hgcal : P.W₀ u ∈ P.calG := ⟨u, hu𝒱, rfl⟩
    have hSσ : P.Sσ σ (P.W₀ u) = P.W₀ u := by
      refine Eq.trans ?_ hS
      unfold PlanFactorization.Sσ PlanFactorization.S
      congr 1; funext x; rw [← hgg x, EReal.toReal_coe]
    have hgv := t32_fixed_eq P h22 σ hgcal hSσ
    set v := D.vσ σ with hvdef
    have hvM : ∀ x, ((v x : ℝ) : EReal) = D.M (P.W₁ (P.W₀ u)) x := fun x => by
      rw [← hgg x, hgv, (p23_W₀_fixed P σ (t32_vσ_spec h22 σ)).1]
    have hvstar : ∀ x, ((v x : ℝ) : EReal) = D.vstar x := fun x => by
      refine le_antisymm (t32_vσ_le σ x) (iSup_le fun τ => ?_)
      have hτ := t32_vσ_spec h22 τ
      have hle : P.W₀ (D.vσ τ) ≤ P.W₀ u := fun p => by
        have := le_iSup (fun σ : D.Policy => ((P.gσ σ p : ℝ) : EReal)) τ
        rw [t32_gσ_eq P h22 τ] at this
        change _ ≤ P.gstar p at this
        have h2 : P.gstar p = ((P.W₀ u p : ℝ) : EReal) := (hg p).symm
        rw [h2] at this
        exact_mod_cast this
      have h1 := hW₁ ⟨_, hτ.1, rfl⟩ hgcal hle
      rw [← (p23_W₀_fixed P τ hτ).1, hvM x]
      calc ((D.Mσ τ (P.W₁ (P.W₀ (D.vσ τ))) x : ℝ) : EReal)
          ≤ ((D.Mσ τ (P.W₁ (P.W₀ u)) x : ℝ) : EReal) := EReal.coe_le_coe_iff.2 (h1 _)
        _ ≤ D.M (P.W₁ (P.W₀ u)) x :=
          le_iSup₂ (f := fun (a : A) (ha : a ∈ D.Γ x) => ((P.W₁ (P.W₀ u) ⟨(x, a), ha⟩ : ℝ) : EReal))
            (τ.1 x) (τ.2.1 x)
    obtain ⟨w, hw, hwT⟩ := h21.2.1 u hu
    have hwv : w = v := funext fun x => by
      have := hwT x; rw [← t32_M_eq_T P hu𝒱, ← hvM x] at this; exact_mod_cast this
    rw [hwv] at hw
    refine ⟨v, hw, hvstar, fun x => ?_⟩
    rw [← t32_M_eq_T P (h21.1 hw), ← hgv, hvM x]
  · rintro ⟨w, hw, hwv, hT⟩
    refine ⟨P.W₀ w, ⟨w, hw, rfl⟩, fun p => ((t32_gstar_eq 𝕍 h21 h22 P hW₀ hw hwv hT).2 p).symm, ?_⟩
    unfold PlanFactorization.S
    congr 1; funext x
    rw [t32_M_eq_T P (h21.1 hw), hT x, EReal.toReal_coe]
  · intro g _ hg _ w hw hwv hT
    have hw𝒱 := h21.1 hw
    obtain ⟨hex, hgs⟩ := t32_gstar_eq 𝕍 h21 h22 P hW₀ hw hwv hT
    have hgw : g = P.W₀ w := funext fun p => by
      have := (hg p).trans (hgs p); exact_mod_cast this
    subst hgw
    refine ⟨hgs, hex, fun σ => ⟨?_, ?_⟩⟩
    · rw [t32_ggreedy_iff P hw𝒱]; exact t32_opt_iff h22 hw𝒱 hwv hT σ
    · rw [t32_ggreedy_iff P hw𝒱]
      constructor
      · exact fun h => ⟨w, hw𝒱, hwv, h⟩
      · rintro ⟨w', _, hw', h⟩
        have : w' = w := funext fun x => by
          have := (hw' x).trans (hwv x).symm; exact_mod_cast this
        rwa [this] at h
