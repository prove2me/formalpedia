-- Prove2me | solution 1 for AutLimits.lemma_22
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:43:18.268915+00:00
-- url     : https://prove2.me/submissions/256c7d21-3f16-48f2-9252-def337ac99c2

import Mathlib
import Definitions.hex_17.hex_2a.Def_AutLimits_Codes
import Theorems.hex_a5.hex_d6.Thm_AutLimits_lemma_17

set_option autoImplicit false

open Matrix Pointwise

open AutLimits

/-- Over `F₂`, Mathlib's `J = [[0, -I], [I, 0]]` is the Gram matrix `Ω` of the standard
symplectic form. -/
private lemma l22_J_eq_omega (k : ℕ) : Matrix.J (Fin k) (ZMod 2) = omegaMat (Fin k) := by
  unfold Matrix.J omegaMat
  congr 1
  ext i j
  by_cases h : i = j
  · subst h; simp
  · simp [h]

/-- Coordinate form of the symplectic form. -/
private lemma l22_symp_eq {k : ℕ} (v w : BVec (Fin k)) :
    symp v w = ∑ i, (v (Sum.inl i) * w (Sum.inr i) + v (Sum.inr i) * w (Sum.inl i)) := by
  unfold symp sympForm omegaMat
  rw [Matrix.toBilin'_apply']
  simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Matrix.fromBlocks, Matrix.one_apply,
    Finset.sum_add_distrib]

private lemma l22_symp_comm {k : ℕ} (v w : BVec (Fin k)) : symp v w = symp w v := by
  rw [l22_symp_eq, l22_symp_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma l22_symp_self {k : ℕ} (v : BVec (Fin k)) : symp v v = 0 := by
  rw [l22_symp_eq]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h2 : (2 : ZMod 2) = 0 := rfl
  linear_combination (v (Sum.inl i) * v (Sum.inr i)) * h2

private lemma l22_symp_add_left {k : ℕ} (u v w : BVec (Fin k)) :
    symp (u + v) w = symp u w + symp v w := by
  rw [l22_symp_eq, l22_symp_eq, l22_symp_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply]
  ring

private lemma l22_symp_smul_left {k : ℕ} (a : ZMod 2) (v w : BVec (Fin k)) :
    symp (a • v) w = a * symp v w := by
  rw [l22_symp_eq, l22_symp_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

private lemma l22_symp_sub_left {k : ℕ} (u v w : BVec (Fin k)) :
    symp (u - v) w = symp u w - symp v w := by
  rw [l22_symp_eq, l22_symp_eq, l22_symp_eq, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.sub_apply]
  ring

private lemma l22_symp_expand {k : ℕ} (a b w : BVec (Fin k)) (c d : ZMod 2) :
    symp (a + c • w) (b + d • w) =
      symp a b + d * symp a w + c * symp w b + c * d * symp w w := by
  simp only [l22_symp_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- Elements of `Sp(2k, F₂)` preserve the symplectic form. -/
private lemma l22_symp_mulVec {k : ℕ} (g : Sp (Fin k)) (v w : BVec (Fin k)) :
    symp (toBMat g *ᵥ v) (toBMat g *ᵥ w) = symp v w := by
  have hg : (toBMat g)ᵀ * omegaMat (Fin k) * toBMat g = omegaMat (Fin k) := by
    have := (SymplecticGroup.mem_iff' (A := toBMat g)).mp g.2
    rw [l22_J_eq_omega] at this
    exact this
  unfold symp sympForm
  rw [Matrix.toBilin'_apply', Matrix.toBilin'_apply']
  rw [Matrix.mulVec_mulVec, ← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hg]

theorem solution (k p : ℕ) (hk : 1 ≤ k) (hp : p.Prime) (hp5 : 5 ≤ p)
    (hSp : p ∣ Nat.card (Sp (Fin k))) (hGL : ¬ p ∣ Nat.card (GLk k))
    {Q : Type} [Fintype Q] [DecidableEq Q] (C : StabilizerCode Q k) (L : LogicalBasis C) :
    ∀ g ∈ logicalActions L (autGates Q), orderOf g ≠ p := by
  intro g hg hord
  -- `p` is coprime to `6`
  have hcop : Nat.Coprime (orderOf g) 6 := by
    rw [hord]
    have h2 : Nat.Coprime p 2 := (Nat.coprime_primes hp Nat.prime_two).mpr (by omega)
    have h3 : Nat.Coprime p 3 := (Nat.coprime_primes hp Nat.prime_three).mpr (by omega)
    exact Nat.Coprime.mul_right h2 h3
  obtain ⟨Λ, hlag, hfin, hΛ⟩ := lemma_17 C L g hg hcop
  -- `g` maps `Λ` into itself
  have hmaps : ∀ x ∈ Λ, Matrix.toLin' (toBMat g) x ∈ Λ := by
    intro x hx
    have h1 : g • x ∈ g • (Λ : Set (BVec (Fin k))) := Set.smul_mem_smul_set hx
    rw [hΛ] at h1
    rw [Matrix.toLin'_apply]
    exact h1
  set f : Module.End (ZMod 2) Λ := (Matrix.toLin' (toBMat g)).restrict hmaps with hf
  have hpow : ∀ n : ℕ, ∀ x : Λ, (((f ^ n) x : Λ) : BVec (Fin k)) = (toBMat g) ^ n *ᵥ x := by
    intro n
    induction n with
    | zero => intro x; simp
    | succ n ih =>
      intro x
      rw [pow_succ', Module.End.mul_apply, pow_succ', ← Matrix.mulVec_mulVec, ← ih]
      simp [hf, LinearMap.restrict_apply, Matrix.toLin'_apply]
  have hgp : (toBMat g) ^ p = 1 := by
    have : g ^ p = 1 := by rw [← hord]; exact pow_orderOf_eq_one g
    have h' := congrArg (fun x : Sp (Fin k) => toBMat x) this
    simpa using h'
  have hfp : f ^ p = 1 := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    rw [hpow p x, hgp]
    simp
  -- the restriction of `g` to `Λ`, as a unit of `End(Λ)`
  set u : (Module.End (ZMod 2) Λ)ˣ := Units.ofPowEqOne f p hfp hp.ne_zero with hu_def
  have hcard : Nat.card (Module.End (ZMod 2) Λ)ˣ = Nat.card (GLk k) := by
    have hfin' : Module.finrank (ZMod 2) Λ = Module.finrank (ZMod 2) (Fin k → ZMod 2) := by
      rw [hfin, Module.finrank_fin_fun]
    let e : Λ ≃ₗ[ZMod 2] (Fin k → ZMod 2) := LinearEquiv.ofFinrankEq _ _ hfin'
    let φ : Module.End (ZMod 2) Λ ≃* Matrix (Fin k) (Fin k) (ZMod 2) :=
      ((e.conjAlgEquiv (ZMod 2)).trans LinearMap.toMatrixAlgEquiv').toMulEquiv
    exact Nat.card_congr (Units.mapEquiv φ).toEquiv
  have hu1 : u = 1 := by
    by_contra hne
    haveI := Fact.mk hp
    have hordu : orderOf u = p := orderOf_eq_prime (Units.pow_ofPowEqOne hfp hp.ne_zero) hne
    have hdvd := orderOf_dvd_natCard u
    rw [hordu, hcard] at hdvd
    exact hGL hdvd
  have hf1 : f = 1 := by
    have := congrArg Units.val hu1
    simpa [hu_def] using this
  have hfix : ∀ x ∈ Λ, toBMat g *ᵥ x = x := by
    intro x hx
    have h1 := congrArg (fun φ : Module.End (ZMod 2) Λ => ((φ ⟨x, hx⟩ : Λ) : BVec (Fin k))) hf1
    simpa [hf, LinearMap.restrict_apply, Matrix.toLin'_apply] using h1
  -- every `g v - v` lies in `Λ`
  have hdiff : ∀ v : BVec (Fin k), toBMat g *ᵥ v - v ∈ Λ := by
    intro v
    set w := toBMat g *ᵥ v - v with hw
    have hwΛ : ∀ y ∈ Λ, symp w y = 0 := by
      intro y hy
      have h1 : symp (toBMat g *ᵥ v) y = symp v y := by
        calc symp (toBMat g *ᵥ v) y = symp (toBMat g *ᵥ v) (toBMat g *ᵥ y) := by rw [hfix y hy]
          _ = symp v y := l22_symp_mulVec g v y
      rw [hw, l22_symp_sub_left, h1, sub_self]
    have hiso : IsTotallyIsotropic (Λ ⊔ Submodule.span (ZMod 2) {w}) := by
      intro a ha b hb
      obtain ⟨a1, ha1, a2, ha2, rfl⟩ := Submodule.mem_sup.mp ha
      obtain ⟨b1, hb1, b2, hb2, rfl⟩ := Submodule.mem_sup.mp hb
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp ha2
      obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.mp hb2
      rw [l22_symp_expand, hlag.1 a1 ha1 b1 hb1, l22_symp_comm a1 w, hwΛ a1 ha1, hwΛ b1 hb1,
        l22_symp_self]
      ring
    have heq := hlag.2 _ le_sup_left hiso
    have : w ∈ Λ ⊔ Submodule.span (ZMod 2) {w} :=
      Submodule.mem_sup_right (Submodule.mem_span_singleton_self w)
    rwa [heq] at this
  -- hence `g² = 1`
  have hsq : (toBMat g) * (toBMat g) = 1 := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro v
    simp only [Matrix.toLin'_apply, Matrix.one_mulVec]
    have h1 := hfix _ (hdiff v)
    rw [Matrix.mulVec_sub] at h1
    rw [← Matrix.mulVec_mulVec]
    funext i
    have h2 := congrFun h1 i
    simp only [Pi.sub_apply] at h2
    have h3 : (2 : ZMod 2) = 0 := rfl
    linear_combination h2 + ((toBMat g *ᵥ v) i - v i) * h3
  have hg2 : g ^ 2 = 1 := by
    apply Subtype.ext
    simp [pow_two, hsq]
  have hdvd2 : p ∣ 2 := hord ▸ orderOf_dvd_of_pow_eq_one hg2
  have := Nat.le_of_dvd (by norm_num) hdvd2
  omega
