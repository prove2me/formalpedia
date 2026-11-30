-- Prove2me | solution 1 for LeblSCV.Germs.germRing_ufd
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T10:07:43.239478+00:00
-- url     : https://prove2.me/submissions/88f0c191-bf02-4446-8f74-8017e598856b

import Mathlib
import Definitions.hex_26.hex_45.Def_LeblSCV_Germs_holomorphicGerms
import Theorems.hex_5a.hex_64.Thm_LeblSCV_Germs_germRing_isDomain
import Theorems.hex_64.hex_92.Thm_LeblSCV_Germs_germRing_wfDvdMonoid
import Theorems.hex_83.hex_35.Thm_LeblSCV_Germs_germRing_equiv_zero
import Theorems.hex_f8.hex_57.Thm_LeblSCV_Germs_germRing_irreducible_prime_succ

open Filter Topology Set Metric

noncomputable section

namespace MainAux
open LeblSCV.Germs

section basics
variable {n : ℕ} {p : Fin n → ℂ}

/-- the germ of a function holomorphic near `p`. -/
def mkGerm (f : (Fin n → ℂ) → ℂ) (hf : ∀ᶠ z in 𝓝 p, DifferentiableAt ℂ f z) : GermRing n p :=
  ⟨(f : (𝓝 p).Germ ℂ), f, hf, rfl⟩

lemma mkGerm_val (f : (Fin n → ℂ) → ℂ) (hf : ∀ᶠ z in 𝓝 p, DifferentiableAt ℂ f z) :
    (mkGerm f hf).1 = (f : (𝓝 p).Germ ℂ) := rfl

lemma exists_rep (g : GermRing n p) : ∃ f : (Fin n → ℂ) → ℂ,
    ∃ hf : (∀ᶠ z in 𝓝 p, DifferentiableAt ℂ f z), g = mkGerm f hf := by
  obtain ⟨f, hf, hfg⟩ := g.2
  exact ⟨f, hf, Subtype.ext hfg.symm⟩

lemma germ_eq_iff (a b : GermRing n p) : a = b ↔ a.1 = b.1 := Subtype.ext_iff

lemma mkGerm_eq_iff {f g : (Fin n → ℂ) → ℂ} (hf : ∀ᶠ z in 𝓝 p, DifferentiableAt ℂ f z)
    (hg : ∀ᶠ z in 𝓝 p, DifferentiableAt ℂ g z) : mkGerm f hf = mkGerm g hg ↔ f =ᶠ[𝓝 p] g := by
  rw [germ_eq_iff, mkGerm_val, mkGerm_val, Filter.Germ.coe_eq]

lemma val_mul (a b : GermRing n p) : (a * b).1 = a.1 * b.1 := rfl
lemma val_add (a b : GermRing n p) : (a + b).1 = a.1 + b.1 := rfl
lemma val_sub (a b : GermRing n p) : (a - b).1 = a.1 - b.1 := rfl
lemma val_one : (1 : GermRing n p).1 = 1 := rfl
lemma val_zero : (0 : GermRing n p).1 = 0 := rfl

/-- evaluation of a germ at the base point. -/
noncomputable def ev (n : ℕ) (p : Fin n → ℂ) : GermRing n p →+* ℂ :=
  (Filter.Germ.valueRingHom).comp (holomorphicGerms n p).subtype

lemma ev_mkGerm (f : (Fin n → ℂ) → ℂ) (hf : ∀ᶠ z in 𝓝 p, DifferentiableAt ℂ f z) :
    ev n p (mkGerm f hf) = f p := rfl

lemma isUnit_iff_ev (g : GermRing n p) : IsUnit g ↔ ev n p g ≠ 0 := by
  constructor
  · intro h
    exact (h.map (ev n p)).ne_zero
  · intro h
    obtain ⟨f, hf, rfl⟩ := exists_rep g
    rw [ev_mkGerm] at h
    have hc : ContinuousAt f p := hf.self_of_nhds.continuousAt
    have hne : ∀ᶠ z in 𝓝 p, f z ≠ 0 := hc.eventually_ne h
    have hinv : ∀ᶠ z in 𝓝 p, DifferentiableAt ℂ (fun z => (f z)⁻¹) z := by
      filter_upwards [hf, hne] with z hz hz0
      exact hz.inv hz0
    refine isUnit_iff_exists_inv.2 ⟨mkGerm _ hinv, ?_⟩
    rw [germ_eq_iff, val_mul, mkGerm_val, mkGerm_val, val_one, ← Filter.Germ.coe_mul,
      ← Filter.Germ.coe_one, Filter.Germ.coe_eq]
    filter_upwards [hne] with z hz
    simp [hz]

end basics

lemma ev_eq_zero_of_not_isUnit {n : ℕ} {p : Fin n → ℂ} {x : GermRing n p} (hx : ¬ IsUnit x) :
    ev n p x = 0 := by
  by_contra h
  exact hx ((isUnit_iff_ev x).2 h)

lemma ufd_of_prime (n : ℕ) (p : Fin n → ℂ)
    (h : ∀ f : GermRing n p, Irreducible f → Prime f) :
    UniqueFactorizationMonoid (GermRing n p) := by
  haveI := germRing_isDomain n p
  haveI := germRing_wfDvdMonoid n p
  exact { irreducible_iff_prime := fun {a} => ⟨h a, Prime.irreducible⟩ }

theorem main (n : ℕ) (p : Fin n → ℂ) :
    ∃ _ : IsDomain (GermRing n p), UniqueFactorizationMonoid (GermRing n p) := by
  have h0 : ∀ m : ℕ, ∃ _ : IsDomain (GermRing m 0), UniqueFactorizationMonoid (GermRing m 0) := by
    intro m
    induction m with
    | zero =>
      refine ⟨germRing_isDomain 0 0, ufd_of_prime 0 0 fun f hf => ?_⟩
      exfalso
      apply hf.ne_zero
      obtain ⟨F, hF, rfl⟩ := exists_rep f
      have := ev_eq_zero_of_not_isUnit hf.not_isUnit
      rw [ev_mkGerm] at this
      rw [germ_eq_iff, mkGerm_val, val_zero, ← Filter.Germ.coe_zero, Filter.Germ.coe_eq]
      exact Eventually.of_forall fun z => by rw [Subsingleton.elim z 0, this]; rfl
    | succ d ih =>
      exact ⟨germRing_isDomain _ _, ufd_of_prime _ _ (germRing_irreducible_prime_succ d ih)⟩
  refine ⟨germRing_isDomain n p, ufd_of_prime n p fun f hf => ?_⟩
  obtain ⟨e⟩ := germRing_equiv_zero n p
  obtain ⟨_, hU⟩ := h0 n
  have : Irreducible (e f) := (MulEquiv.irreducible_iff e).2 hf
  have hp : Prime (e f) := UniqueFactorizationMonoid.irreducible_iff_prime.1 this
  exact (MulEquiv.prime_iff e).1 hp

end MainAux

end

open LeblSCV.Germs in
theorem solution (n : ℕ) (p : Fin n → ℂ) :
    ∃ _ : IsDomain (GermRing n p), UniqueFactorizationMonoid (GermRing n p) :=
  MainAux.main n p
