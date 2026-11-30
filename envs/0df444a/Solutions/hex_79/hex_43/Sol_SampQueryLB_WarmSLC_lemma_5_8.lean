-- Prove2me | solution 1 for SampQueryLB.WarmSLC.lemma_5_8
-- status  : ACCEPTED   (prove)
-- author  : @shosonoda
-- created : 2026-11-28T01:12:32.698688+00:00
-- url     : https://prove2.me/submissions/f7041e1c-4aa5-4248-a204-ca1a33a7c0ff

import Mathlib
import Definitions.hex_83.hex_a6.Def_LogConcaveQuery
import Definitions.hex_06.hex_46.Def_SampQueryLB_WarmSLC_Model
import Definitions.hex_76.hex_ce.Def_SampQueryLB_WarmSLC_HardFamily
import Definitions.hex_ed.hex_7b.Def_SampQueryLB_WarmSLC_Experiments

/-!
This file is assembled from the modules
  P2M.SampQueryLB.Tensor.Telescope
  P2M.SampQueryLB.Tensor.Slots
  P2M.SampQueryLB.Tensor.Groups
  P2M.SampQueryLB.Tensor.Angle
  P2M.SampQueryLB.Tensor.Levels
  P2M.SampQueryLB.Tensor.Cutoff
  P2M.SampQueryLB.Tensor.Feat
  P2M.SampQueryLB.Tensor.Defect
  P2M.SampQueryLB.Lemma58
of a development library; each module is kept in a section of its own.
-/

-- ==================== P2M.SampQueryLB.Tensor.Telescope ====================

section

/-!
# A telescoping estimate for products of orthogonal projections

Used for the angle between two tensor subspaces (Zhou, Suzuki, arXiv:2611.05813, Appendix A,
Lemmas A.1 and A.2). Let `R_1, …, R_m` be orthogonal projections of a real inner product space, not
necessarily commuting, and `Π = (1 − R_1) ⋯ (1 − R_m)`. Then for all `X`, `Y`

`(⟨X, Y⟩ − ⟨X, Π Y⟩)² ≤ (Σ_g ‖R_g X‖²) (‖Y‖² − ‖Π Y‖²)`,

because `Y − Π Y = Σ_g R_g Π_{>g} Y` and `Σ_g ‖R_g Π_{>g} Y‖² = ‖Y‖² − ‖Π Y‖²` by Pythagoras for each
projection. In particular `⟨X, Y⟩² ≤ (Σ_g ‖R_g X‖²) ‖Y‖²` when `Π Y = 0` (`telescope_zero`), which
replaces the simultaneous diagonalization of commuting projections in Lemma A.2. Applied twice
(`two_level`) it also replaces the dual tensor of Lemma A.1.
-/

open scoped RealInnerProductSpace

namespace SampQueryLB.Dev.Tensor

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- An orthogonal projection, as an endomorphism: idempotent and symmetric. -/
structure IsProj (R : Module.End ℝ H) : Prop where
  idem : ∀ x, R (R x) = R x
  symm : ∀ x y, ⟪R x, y⟫ = ⟪x, R y⟫

lemma IsProj.inner_self {R : Module.End ℝ H} (hR : IsProj R) (x y : H) :
    ⟪R x, R y⟫ = ⟪x, R y⟫ := by
  rw [hR.symm, hR.idem]

lemma IsProj.norm_sq {R : Module.End ℝ H} (hR : IsProj R) (y : H) :
    ‖y‖ ^ 2 = ‖R y‖ ^ 2 + ‖y - R y‖ ^ 2 := by
  have h0 : ⟪R y, y - R y⟫ = 0 := by
    rw [inner_sub_right, hR.inner_self y y, hR.symm y y, sub_self]
  have h1 : y = R y + (y - R y) := by abel
  calc ‖y‖ ^ 2 = ‖R y + (y - R y)‖ ^ 2 := by rw [← h1]
    _ = ‖R y‖ ^ 2 + ‖y - R y‖ ^ 2 := by rw [norm_add_sq_real, h0]; ring

lemma IsProj.norm_le {R : Module.End ℝ H} (hR : IsProj R) (y : H) : ‖R y‖ ≤ ‖y‖ := by
  have h := hR.norm_sq y
  have h1 : ‖R y‖ ^ 2 ≤ ‖y‖ ^ 2 := by nlinarith [sq_nonneg ‖y - R y‖]
  exact le_of_sq_le_sq h1 (norm_nonneg _)

lemma IsProj.norm_sub_le {R : Module.End ℝ H} (hR : IsProj R) (y : H) : ‖y - R y‖ ≤ ‖y‖ := by
  have h := hR.norm_sq y
  have h1 : ‖y - R y‖ ^ 2 ≤ ‖y‖ ^ 2 := by nlinarith [sq_nonneg ‖R y‖]
  exact le_of_sq_le_sq h1 (norm_nonneg _)

/-- `(1 − R_1) ⋯ (1 − R_m)`. -/
def killOp (Rs : List (Module.End ℝ H)) : Module.End ℝ H := (Rs.map fun R => 1 - R).prod

lemma killOp_nil : killOp ([] : List (Module.End ℝ H)) = 1 := rfl

lemma killOp_cons (R : Module.End ℝ H) (Rs : List (Module.End ℝ H)) (y : H) :
    killOp (R :: Rs) y = killOp Rs y - R (killOp Rs y) := by
  simp [killOp, List.map_cons, List.prod_cons]

lemma add_sq_le_of_sq_le {d e p q u v : ℝ} (hd : d ^ 2 ≤ q * v) (he : e ^ 2 ≤ p * u)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (d + e) ^ 2 ≤ (p + q) * (u + v) := by
  have h1 : (d * e) ^ 2 ≤ ((p * v + q * u) / 2) ^ 2 := by
    have h2 : d ^ 2 * e ^ 2 ≤ q * v * (p * u) :=
      mul_le_mul hd he (sq_nonneg e) (mul_nonneg hq hv)
    nlinarith [sq_nonneg (p * v - q * u)]
  have h3 : |d * e| ≤ (p * v + q * u) / 2 :=
    abs_le_of_sq_le_sq h1 (by positivity)
  have h4 := (abs_le.1 h3).2
  nlinarith

/-- **The telescoping estimate.** -/
theorem telescope (Rs : List (Module.End ℝ H)) (hRs : ∀ R ∈ Rs, IsProj R) (X Y : H) :
    (⟪X, Y⟫ - ⟪X, killOp Rs Y⟫) ^ 2 ≤
        (Rs.map fun R => ‖R X‖ ^ 2).sum * (‖Y‖ ^ 2 - ‖killOp Rs Y‖ ^ 2) ∧
      ‖killOp Rs Y‖ ≤ ‖Y‖ := by
  induction Rs with
  | nil => simp [killOp_nil]
  | cons R Rs ih =>
    have hR : IsProj R := hRs R List.mem_cons_self
    obtain ⟨ih1, ih2⟩ := ih fun R' hR' => hRs R' (List.mem_cons_of_mem _ hR')
    obtain ⟨Y', hY'⟩ : ∃ Y' : H, Y' = killOp Rs Y := ⟨_, rfl⟩
    rw [← hY'] at ih1 ih2
    rw [killOp_cons, ← hY']
    have hpy := hR.norm_sq Y'
    have hS : 0 ≤ (Rs.map fun R => ‖R X‖ ^ 2).sum :=
      List.sum_nonneg fun x hx => by
        obtain ⟨R', _, rfl⟩ := List.mem_map.1 hx
        positivity
    have hv : 0 ≤ ‖Y‖ ^ 2 - ‖Y'‖ ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg Y') ih2 2
      linarith
    have he : ⟪X, R Y'⟫ ^ 2 ≤ ‖R X‖ ^ 2 * ‖R Y'‖ ^ 2 := by
      rw [← hR.inner_self X Y', ← mul_pow]
      have h1 := abs_le.1 (abs_real_inner_le_norm (R X) (R Y'))
      exact sq_le_sq' h1.1 h1.2
    constructor
    · have e1 : ⟪X, Y⟫ - ⟪X, Y' - R Y'⟫ = (⟪X, Y⟫ - ⟪X, Y'⟫) + ⟪X, R Y'⟫ := by
        rw [inner_sub_right]; ring
      have e2 : ‖Y‖ ^ 2 - ‖Y' - R Y'‖ ^ 2 = ‖R Y'‖ ^ 2 + (‖Y‖ ^ 2 - ‖Y'‖ ^ 2) := by
        rw [hpy]; ring
      rw [e1, e2, List.map_cons, List.sum_cons]
      exact add_sq_le_of_sq_le ih1 he (sq_nonneg _) hS (sq_nonneg _) hv
    · exact (hR.norm_sub_le Y').trans ih2

/-- If the product of the complements annihilates `Y`, then
`⟨X, Y⟩² ≤ (Σ_g ‖R_g X‖²) ‖Y‖²`. -/
theorem telescope_zero (Rs : List (Module.End ℝ H)) (hRs : ∀ R ∈ Rs, IsProj R) (X Y : H)
    (hY : killOp Rs Y = 0) :
    ⟪X, Y⟫ ^ 2 ≤ (Rs.map fun R => ‖R X‖ ^ 2).sum * ‖Y‖ ^ 2 := by
  have h := (telescope Rs hRs X Y).1
  rw [hY, inner_zero_right, norm_zero] at h
  simpa using h

/-- **Two levels.** Each projection `R g` of a list comes with a second list `Ss g`. If `Y` is
annihilated by the complements of the `R g`, `X` by the complements of every `Ss g`, and
`‖S (R g) W‖ ≤ a ‖R g W‖` for `S` in `Ss g`, then `⟨X, Y⟩² ≤ N₂ N₁ a² ‖X‖² ‖Y‖²`, with `N₂`, `N₁`
bounds for the lengths of the lists. -/
theorem two_level {γ : Type*} (gs : List γ) (R : γ → Module.End ℝ H)
    (Ss : γ → List (Module.End ℝ H)) (hRs : ∀ g ∈ gs, IsProj (R g))
    (hSs : ∀ g ∈ gs, ∀ S ∈ Ss g, IsProj S) {a : ℝ}
    (hdecay : ∀ g ∈ gs, ∀ S ∈ Ss g, ∀ W : H, ‖S (R g W)‖ ≤ a * ‖R g W‖) {N₁ N₂ : ℕ}
    (hN₁ : ∀ g ∈ gs, (Ss g).length ≤ N₁) (hN₂ : gs.length ≤ N₂) (X Y : H)
    (hY : killOp (gs.map R) Y = 0) (hX : ∀ g ∈ gs, killOp (Ss g) X = 0) :
    ⟪X, Y⟫ ^ 2 ≤ (N₂ : ℝ) * N₁ * a ^ 2 * ‖X‖ ^ 2 * ‖Y‖ ^ 2 := by
  have hone : ∀ g ∈ gs, ‖R g X‖ ^ 2 ≤ (N₁ : ℝ) * a ^ 2 * ‖X‖ ^ 2 := by
    intro g hg
    have hRp := hRs g hg
    obtain ⟨t, ht⟩ : ∃ t : ℝ, t = ‖R g X‖ ^ 2 := ⟨_, rfl⟩
    have ht0 : 0 ≤ t := by rw [ht]; positivity
    have h1 := telescope_zero (Ss g) (hSs g hg) (R g X) X (hX g hg)
    have h2 : ⟪R g X, X⟫ = t := by
      rw [ht, hRp.symm X X, ← hRp.inner_self X X, real_inner_self_eq_norm_sq]
    have h3 : ((Ss g).map fun S => ‖S (R g X)‖ ^ 2).sum ≤ (N₁ : ℝ) * (a ^ 2 * t) := by
      have h4 : ∀ x ∈ (Ss g).map (fun S => ‖S (R g X)‖ ^ 2), x ≤ a ^ 2 * t := by
        intro x hx
        obtain ⟨S, hS, rfl⟩ := List.mem_map.1 hx
        have h5 := hdecay g hg S hS X
        have h6 := pow_le_pow_left₀ (norm_nonneg _) h5 2
        rw [mul_pow, ← ht] at h6
        exact h6
      have h7 := List.sum_le_card_nsmul _ _ h4
      rw [List.length_map, nsmul_eq_mul] at h7
      have h8 : ((Ss g).length : ℝ) * (a ^ 2 * t) ≤ (N₁ : ℝ) * (a ^ 2 * t) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hN₁ g hg) (by positivity)
      exact h7.trans h8
    rw [h2] at h1
    have h9 : t ^ 2 ≤ (N₁ : ℝ) * (a ^ 2 * t) * ‖X‖ ^ 2 :=
      h1.trans (mul_le_mul_of_nonneg_right h3 (sq_nonneg _))
    rw [← ht]
    rcases eq_or_lt_of_le ht0 with h0 | hpos
    · rw [← h0]; positivity
    · have h10 : t * t ≤ (N₁ : ℝ) * a ^ 2 * ‖X‖ ^ 2 * t := by nlinarith
      exact le_of_mul_le_mul_right h10 hpos
  have hproj : ∀ R' ∈ gs.map R, IsProj R' := by
    intro R' hR'
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hR'
    exact hRs g hg
  have h1 := telescope_zero (gs.map R) hproj X Y hY
  have h2 : ((gs.map R).map fun R' => ‖R' X‖ ^ 2).sum ≤
      (N₂ : ℝ) * ((N₁ : ℝ) * a ^ 2 * ‖X‖ ^ 2) := by
    have h4 : ∀ x ∈ (gs.map R).map (fun R' => ‖R' X‖ ^ 2), x ≤ (N₁ : ℝ) * a ^ 2 * ‖X‖ ^ 2 := by
      intro x hx
      obtain ⟨R', hR', rfl⟩ := List.mem_map.1 hx
      obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hR'
      exact hone g hg
    have h7 := List.sum_le_card_nsmul _ _ h4
    rw [List.length_map, List.length_map, nsmul_eq_mul] at h7
    exact h7.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hN₂) (by positivity))
  calc ⟪X, Y⟫ ^ 2 ≤ ((gs.map R).map fun R' => ‖R' X‖ ^ 2).sum * ‖Y‖ ^ 2 := h1
    _ ≤ (N₂ : ℝ) * ((N₁ : ℝ) * a ^ 2 * ‖X‖ ^ 2) * ‖Y‖ ^ 2 :=
        mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
    _ = _ := by ring

/-- If the projections of a list commute and the complements of two of them (at different
indices) already annihilate `Z`, then so does the product of all the complements. -/
lemma killOp_map_eq_zero {γ : Type*} [DecidableEq γ] (gs : List γ) (R : γ → Module.End ℝ H)
    (hcomm : ∀ g ∈ gs, ∀ g' ∈ gs, Commute (R g) (R g')) {g₁ g₂ : γ} (h₁ : g₁ ∈ gs)
    (h₂ : g₂ ∈ gs) (hne : g₁ ≠ g₂) (Z : H) (hZ : (1 - R g₁) ((1 - R g₂) Z) = 0) :
    killOp (gs.map R) Z = 0 := by
  have h₂' : g₂ ∈ gs.erase g₁ := (List.mem_erase_of_ne hne.symm).2 h₂
  have hperm : gs.Perm (((gs.erase g₁).erase g₂) ++ [g₁, g₂]) := by
    have p1 : gs.Perm (g₁ :: gs.erase g₁) := List.perm_cons_erase h₁
    have p2 : (gs.erase g₁).Perm (g₂ :: (gs.erase g₁).erase g₂) := List.perm_cons_erase h₂'
    have p3 : (g₁ :: gs.erase g₁).Perm (g₁ :: g₂ :: (gs.erase g₁).erase g₂) := p2.cons g₁
    have p4 : (g₁ :: g₂ :: (gs.erase g₁).erase g₂).Perm (((gs.erase g₁).erase g₂) ++ [g₁, g₂]) :=
      (List.perm_append_comm (l₁ := [g₁, g₂]) (l₂ := (gs.erase g₁).erase g₂))
    exact (p1.trans p3).trans p4
  have hpw : (gs.map fun g => 1 - R g).Pairwise Commute := by
    refine List.pairwise_of_forall_mem_list fun A hA B hB => ?_
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hA
    obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hB
    exact (Commute.one_left _).sub_left ((Commute.one_right _).sub_right (hcomm g hg g' hg'))
  have hprod : killOp (gs.map R) =
      ((((gs.erase g₁).erase g₂) ++ [g₁, g₂]).map fun g => 1 - R g).prod := by
    unfold killOp
    rw [List.map_map]
    exact List.Perm.prod_eq' (hperm.map _) hpw
  rw [hprod, List.map_append, List.prod_append]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [Module.End.mul_apply, Module.End.mul_apply, hZ, map_zero]

end SampQueryLB.Dev.Tensor

end

-- ==================== P2M.SampQueryLB.Tensor.Slots ====================

section

/-!
# Projections acting on the slots of a tensor

A tensor of order `M` over `ℝ^n` is a function of a multi-index `ι : M → Fin n`. For a slot `m` and
vectors `a`, `b`, `slotOp m a b` is the rank-one operator `a bᵀ` acting on slot `m`:

`(slotOp m a b T)(ι) = a(ι m) Σ_c b(c) T(ι[m ↦ c])`.

Everything follows from one change of variables, the involution `(ι, c) ↦ (ι[m ↦ c], ι m)`
(`sum_swap`): the adjoint of `slotOp m a b` is `slotOp m b a`; operators at the same slot compose
like rank-one matrices; operators at different slots commute; and a pure tensor `⊗ v_m` is mapped
to `⟨b, v_m⟩` times the pure tensor with `v_m` replaced by `a`. For a unit vector `w`,
`slotOp m w w` is the orthogonal projection onto `w` in slot `m`, and `slotProd l w` is the
projection onto `⊗_{m ∈ l} w_m` in the slots of a list `l` without repetition. These are the
projections `R_{b,ν}` of the proof of Lemma A.2 of Zhou, Suzuki, arXiv:2611.05813 (p. 91).
-/

open scoped RealInnerProductSpace

namespace SampQueryLB.Dev.Tensor

variable {M : Type*} [Fintype M] [DecidableEq M] {n : ℕ}

/-- Tensors of order `M` over `ℝ^n`. -/
abbrev Ten (M : Type*) [Fintype M] [DecidableEq M] (n : ℕ) := EuclideanSpace ℝ (M → Fin n)

lemma inner_ten (T T' : Ten M n) : ⟪T, T'⟫ = ∑ ι, T ι * T' ι := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun ι _ => ?_
  simp [mul_comm]

/-- The change of variables `(ι, c) ↦ (ι[m ↦ c], ι m)`. -/
lemma sum_swap (m : M) (Ψ : (M → Fin n) → Fin n → ℝ) :
    ∑ ι, ∑ c, Ψ ι c = ∑ ι, ∑ c, Ψ (Function.update ι m c) (ι m) := by
  let e : (M → Fin n) × Fin n ≃ (M → Fin n) × Fin n :=
    { toFun := fun p => (Function.update p.1 m p.2, p.1 m)
      invFun := fun p => (Function.update p.1 m p.2, p.1 m)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  exact (Equiv.sum_comp e (fun p => Ψ p.1 p.2)).symm

/-- The rank-one operator `a bᵀ` acting on slot `m`. -/
def slotOp (m : M) (a b : Fin n → ℝ) : Module.End ℝ (Ten M n) where
  toFun T := WithLp.toLp 2 fun ι => a (ι m) * ∑ c, b c * T (Function.update ι m c)
  map_add' T T' := by
    ext ι
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' r T := by
    ext ι
    simp [Finset.mul_sum, mul_left_comm]

lemma slotOp_apply (m : M) (a b : Fin n → ℝ) (T : Ten M n) (ι : M → Fin n) :
    slotOp m a b T ι = a (ι m) * ∑ c, b c * T (Function.update ι m c) := rfl

/-- The adjoint of `a bᵀ` is `b aᵀ`. -/
lemma slotOp_adjoint (m : M) (a b : Fin n → ℝ) (T T' : Ten M n) :
    ⟪slotOp m a b T, T'⟫ = ⟪T, slotOp m b a T'⟫ := by
  rw [inner_ten, inner_ten]
  have h1 : ∀ ι : M → Fin n, slotOp m a b T ι * T' ι =
      ∑ c, a (ι m) * b c * T (Function.update ι m c) * T' ι := by
    intro ι
    rw [slotOp_apply, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun c _ => by ring
  have h2 : ∀ ι : M → Fin n, T ι * slotOp m b a T' ι =
      ∑ c, a c * b (ι m) * T ι * T' (Function.update ι m c) := by
    intro ι
    rw [slotOp_apply, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by ring
  simp_rw [h1, h2]
  rw [sum_swap m]
  simp

/-- Two operators at the same slot compose like rank-one matrices. -/
lemma slotOp_comp_same (m : M) (a b a' b' : Fin n → ℝ) (T : Ten M n) :
    slotOp m a b (slotOp m a' b' T) = (∑ c, b c * a' c) • slotOp m a b' T := by
  ext ι
  rw [PiLp.smul_apply, smul_eq_mul, slotOp_apply, slotOp_apply]
  have h : ∀ c : Fin n, b c * slotOp m a' b' T (Function.update ι m c) =
      b c * a' c * ∑ c', b' c' * T (Function.update ι m c') := by
    intro c
    rw [slotOp_apply]
    simp only [Function.update_self, Function.update_idem]
    ring
  simp_rw [h]
  rw [← Finset.sum_mul]
  ring

/-- Operators at different slots commute. -/
lemma slotOp_comm {m m' : M} (hne : m ≠ m') (a b a' b' : Fin n → ℝ) (T : Ten M n) :
    slotOp m a b (slotOp m' a' b' T) = slotOp m' a' b' (slotOp m a b T) := by
  ext ι
  rw [slotOp_apply, slotOp_apply]
  have h1 : ∀ c : Fin n, b c * slotOp m' a' b' T (Function.update ι m c) =
      ∑ c', a' (ι m') * (b c * b' c') *
        T (Function.update (Function.update ι m c) m' c') := by
    intro c
    rw [slotOp_apply, Function.update_of_ne hne.symm, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c' _ => by ring
  have h2 : ∀ c' : Fin n, b' c' * slotOp m a b T (Function.update ι m' c') =
      ∑ c, a (ι m) * (b c * b' c') *
        T (Function.update (Function.update ι m c) m' c') := by
    intro c'
    rw [slotOp_apply, Function.update_of_ne hne, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Function.update_comm hne.symm]
    ring
  simp_rw [h1, h2, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun c _ => by ring

lemma slotOp_commute {m m' : M} (hne : m ≠ m') (a b a' b' : Fin n → ℝ) :
    Commute (slotOp (n := n) m a b) (slotOp m' a' b') :=
  LinearMap.ext fun T => slotOp_comm hne a b a' b' T

/-- `w` is a unit vector. -/
def IsUnitVec (w : Fin n → ℝ) : Prop := ∑ c, w c * w c = 1

/-- For a unit vector `w`, `w wᵀ` at slot `m` is an orthogonal projection. -/
lemma slotOp_isProj (m : M) {w : Fin n → ℝ} (hw : IsUnitVec w) :
    IsProj (slotOp (M := M) m w w) where
  idem T := by rw [slotOp_comp_same, hw, one_smul]
  symm T T' := slotOp_adjoint m w w T T'

lemma norm_sq_slotOp (m : M) (a : Fin n → ℝ) {b : Fin n → ℝ} (hb : IsUnitVec b) (Z : Ten M n) :
    ‖slotOp m a b Z‖ ^ 2 = (∑ c, a c * a c) * ‖slotOp m b b Z‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, slotOp_adjoint, slotOp_comp_same, real_inner_smul_right,
    ← (slotOp_isProj m hb).inner_self Z Z, real_inner_self_eq_norm_sq]

/-- For unit vectors, `‖P_a P_b Z‖ = |⟨a, b⟩| ‖P_b Z‖` at one slot. -/
lemma norm_slotOp_slotOp (m : M) {a b : Fin n → ℝ} (ha : IsUnitVec a) (hb : IsUnitVec b)
    (Z : Ten M n) :
    ‖slotOp m a a (slotOp m b b Z)‖ = |∑ c, a c * b c| * ‖slotOp m b b Z‖ := by
  rw [slotOp_comp_same, norm_smul, Real.norm_eq_abs]
  congr 1
  have h := norm_sq_slotOp m a hb Z
  rw [ha, one_mul] at h
  exact le_antisymm (le_of_sq_le_sq h.le (norm_nonneg _)) (le_of_sq_le_sq h.ge (norm_nonneg _))

/-! ## Pure tensors -/

/-- The pure tensor `⊗_m v_m`. -/
def pureT (v : M → Fin n → ℝ) : Ten M n := WithLp.toLp 2 fun ι => ∏ m, v m (ι m)

lemma pureT_apply (v : M → Fin n → ℝ) (ι : M → Fin n) : pureT v ι = ∏ m, v m (ι m) := rfl

lemma slotOp_pureT (m : M) (a b : Fin n → ℝ) (v : M → Fin n → ℝ) :
    slotOp m a b (pureT v) = (∑ c, b c * v m c) • pureT (Function.update v m a) := by
  ext ι
  rw [PiLp.smul_apply, smul_eq_mul, slotOp_apply]
  have h1 : ∀ c : Fin n, pureT v (Function.update ι m c) =
      v m c * ∏ m' ∈ Finset.univ.erase m, v m' (ι m') := by
    intro c
    rw [pureT_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m),
      Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun m' hm' => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hm')]
  have h2 : pureT (Function.update v m a) ι =
      a (ι m) * ∏ m' ∈ Finset.univ.erase m, v m' (ι m') := by
    rw [pureT_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m),
      Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun m' hm' => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hm')]
  simp_rw [h1]
  rw [h2]
  have h3 : ∀ c : Fin n, b c * (v m c * ∏ m' ∈ Finset.univ.erase m, v m' (ι m')) =
      b c * v m c * ∏ m' ∈ Finset.univ.erase m, v m' (ι m') := fun c => by ring
  simp_rw [h3]
  rw [← Finset.sum_mul]
  ring

lemma inner_pureT (v v' : M → Fin n → ℝ) :
    ⟪pureT v, pureT v'⟫ = ∏ m, ∑ c, v m c * v' m c := by
  rw [inner_ten, Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun ι _ => ?_
  rw [pureT_apply, pureT_apply, Finset.prod_mul_distrib]

lemma norm_pureT {v : M → Fin n → ℝ} (hv : ∀ m, IsUnitVec (v m)) : ‖pureT v‖ = 1 := by
  have h : ‖pureT v‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_pureT]
    exact Finset.prod_eq_one fun m _ => hv m
  have h0 : (0 : ℝ) ≤ ‖pureT v‖ := norm_nonneg _
  nlinarith

end SampQueryLB.Dev.Tensor

end

-- ==================== P2M.SampQueryLB.Tensor.Groups ====================

section

/-!
# Projections onto a pure tensor in a group of slots

`slotProd l w` is the composition of the one-slot projections onto `w_m`, `m ∈ l`: the orthogonal
projection onto `⊗_{m ∈ l} w_m` in the slots of `l`, tensored with the identity on the other slots
(the operators `R_{b,ν}` of the proof of Lemma A.2 of Zhou, Suzuki, arXiv:2611.05813, p. 91).

* `slotProd_isProj`: it is an orthogonal projection (for a list without repetition);
* `slotProd_commute`: projections for disjoint groups commute;
* `slotProd_pureT`: a pure tensor `⊗ v_m` is mapped to `Π_{m ∈ l} ⟨w_m, v_m⟩` times the pure tensor
  with the slots of `l` replaced by `w`;
* `norm_slotProd_of_fix`: on the range of a projection `slotProd g b` with `h ⊆ g`,
  `‖slotProd h a Z‖ = Π_{m ∈ h} |⟨a_m, b_m⟩| ‖Z‖`;
* `norm_sq_double_defect`: for two disjoint groups,
  `‖(1 − R₁)(1 − R₂) ⊗v‖² = (1 − θ₁²)(1 − θ₂²)`, which is of second order when `v` is close to `w`.
-/

open scoped RealInnerProductSpace

namespace SampQueryLB.Dev.Tensor

variable {M : Type*} [Fintype M] [DecidableEq M] {n : ℕ}

/-- The projection onto `⊗_{m ∈ l} w_m` in the slots of the list `l`. -/
def slotProd (l : List M) (w : M → Fin n → ℝ) : Module.End ℝ (Ten M n) :=
  (l.map fun m => slotOp m (w m) (w m)).prod

lemma slotProd_nil (w : M → Fin n → ℝ) (T : Ten M n) : slotProd [] w T = T := rfl

lemma slotProd_cons (m : M) (l : List M) (w : M → Fin n → ℝ) (T : Ten M n) :
    slotProd (m :: l) w T = slotOp m (w m) (w m) (slotProd l w T) := by
  simp [slotProd]

lemma slotOp_commute_slotProd {m : M} {l : List M} (hm : m ∉ l) (a b : Fin n → ℝ)
    (w : M → Fin n → ℝ) : Commute (slotOp (n := n) m a b) (slotProd l w) := by
  refine Commute.list_prod_right _ _ fun x hx => ?_
  obtain ⟨m', hm', rfl⟩ := List.mem_map.1 hx
  exact slotOp_commute (fun h : m = m' => hm (by rw [h]; exact hm')) _ _ _ _

lemma slotOp_slotProd_comm {m : M} {l : List M} (hm : m ∉ l) (a b : Fin n → ℝ)
    (w : M → Fin n → ℝ) (T : Ten M n) :
    slotOp m a b (slotProd l w T) = slotProd l w (slotOp m a b T) :=
  LinearMap.congr_fun (slotOp_commute_slotProd hm a b w).eq T

lemma slotProd_commute {l l' : List M} (hd : ∀ m ∈ l, m ∉ l') (w w' : M → Fin n → ℝ) :
    Commute (slotProd (n := n) l w) (slotProd l' w') := by
  refine Commute.list_prod_left _ _ fun x hx => ?_
  obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hx
  exact slotOp_commute_slotProd (hd m hm) _ _ _

lemma slotProd_comm {l l' : List M} (hd : ∀ m ∈ l, m ∉ l') (w w' : M → Fin n → ℝ)
    (T : Ten M n) : slotProd l w (slotProd l' w' T) = slotProd l' w' (slotProd l w T) :=
  LinearMap.congr_fun (slotProd_commute hd w w').eq T

lemma slotProd_isProj {l : List M} (hl : l.Nodup) {w : M → Fin n → ℝ}
    (hw : ∀ m ∈ l, IsUnitVec (w m)) : IsProj (slotProd l w) := by
  induction l with
  | nil => exact ⟨fun _ => rfl, fun _ _ => rfl⟩
  | cons m l ih =>
    rw [List.nodup_cons] at hl
    have hP := slotOp_isProj (M := M) m (hw m List.mem_cons_self)
    have hR := ih hl.2 fun m' hm' => hw m' (List.mem_cons_of_mem _ hm')
    constructor
    · intro T
      rw [slotProd_cons, slotProd_cons, ← slotOp_slotProd_comm hl.1, hP.idem, hR.idem]
    · intro T T'
      rw [slotProd_cons, slotProd_cons, hP.symm, hR.symm, slotOp_slotProd_comm hl.1]

/-- `v` with the slots of `l` replaced by `w`. -/
def repl (l : List M) (w v : M → Fin n → ℝ) : M → Fin n → ℝ := fun m => if m ∈ l then w m else v m

omit [Fintype M] in
lemma repl_of_mem {l : List M} (w v : M → Fin n → ℝ) {m : M} (hm : m ∈ l) :
    repl l w v m = w m := if_pos hm

omit [Fintype M] in
lemma repl_of_notMem {l : List M} (w v : M → Fin n → ℝ) {m : M} (hm : m ∉ l) :
    repl l w v m = v m := if_neg hm

omit [Fintype M] in
lemma repl_isUnitVec {l : List M} {w v : M → Fin n → ℝ} (hw : ∀ m ∈ l, IsUnitVec (w m))
    (hv : ∀ m, IsUnitVec (v m)) (m : M) : IsUnitVec (repl l w v m) := by
  by_cases hm : m ∈ l
  · rw [repl_of_mem w v hm]; exact hw m hm
  · rw [repl_of_notMem w v hm]; exact hv m

/-- The action on a pure tensor. -/
lemma slotProd_pureT {l : List M} (hl : l.Nodup) (w v : M → Fin n → ℝ) :
    slotProd l w (pureT v) =
      (l.map fun m => ∑ c, w m c * v m c).prod • pureT (repl l w v) := by
  induction l with
  | nil =>
    have h : repl [] w v = v := by
      funext m
      simp [repl]
    simp [slotProd_nil, h]
  | cons m l ih =>
    rw [List.nodup_cons] at hl
    have h : Function.update (repl l w v) m (w m) = repl (m :: l) w v := by
      funext m'
      by_cases hm' : m' = m
      · subst hm'
        rw [Function.update_self, repl_of_mem w v List.mem_cons_self]
      · rw [Function.update_of_ne hm']
        by_cases hl' : m' ∈ l
        · rw [repl_of_mem w v hl', repl_of_mem w v (List.mem_cons_of_mem _ hl')]
        · rw [repl_of_notMem w v hl', repl_of_notMem w v (by simp [hm', hl'])]
    rw [slotProd_cons, ih hl.2, map_smul, slotOp_pureT, repl_of_notMem w v hl.1, h, smul_smul,
      List.map_cons, List.prod_cons, mul_comm]

/-- A member of the range of `slotProd l w` is fixed by the one-slot projections of `l`. -/
lemma slotOp_slotProd_fix {m : M} {l : List M} (hm : m ∈ l) {w : M → Fin n → ℝ}
    (hw : IsUnitVec (w m)) (T : Ten M n) :
    slotOp m (w m) (w m) (slotProd l w T) = slotProd l w T := by
  induction l with
  | nil => simp at hm
  | cons m' l ih =>
    rw [slotProd_cons]
    by_cases h : m = m'
    · subst h
      exact (slotOp_isProj m hw).idem _
    · have hml : m ∈ l := by
        rcases List.mem_cons.1 hm with h' | h'
        · exact absurd h' h
        · exact h'
      rw [slotOp_comm h, ih hml]

/-- On vectors fixed by the one-slot projections onto `b_m`, `m ∈ h`, the projection onto
`⊗_{m ∈ h} a_m` multiplies the norm by `Π_{m ∈ h} |⟨a_m, b_m⟩|`. -/
lemma norm_slotProd_of_fix {h : List M} (hh : h.Nodup) {a b : M → Fin n → ℝ}
    (ha : ∀ m ∈ h, IsUnitVec (a m)) (hb : ∀ m ∈ h, IsUnitVec (b m)) (Z : Ten M n)
    (hfix : ∀ m ∈ h, slotOp m (b m) (b m) Z = Z) :
    ‖slotProd h a Z‖ = (h.map fun m => |∑ c, a m c * b m c|).prod * ‖Z‖ := by
  induction h with
  | nil => simp [slotProd_nil]
  | cons m h ih =>
    rw [List.nodup_cons] at hh
    have ih' := ih hh.2 (fun m' hm' => ha m' (List.mem_cons_of_mem _ hm'))
      (fun m' hm' => hb m' (List.mem_cons_of_mem _ hm'))
      (fun m' hm' => hfix m' (List.mem_cons_of_mem _ hm'))
    have hfix' : slotOp m (b m) (b m) (slotProd h a Z) = slotProd h a Z := by
      rw [slotOp_slotProd_comm hh.1, hfix m List.mem_cons_self]
    rw [slotProd_cons, ← hfix', norm_slotOp_slotOp m (ha m List.mem_cons_self)
      (hb m List.mem_cons_self), hfix', ih', List.map_cons, List.prod_cons, mul_assoc]

/-- The defect of a pure tensor of unit vectors with respect to one group. -/
lemma norm_sq_defect {g : List M} (hg : g.Nodup) {w v : M → Fin n → ℝ}
    (hw : ∀ m ∈ g, IsUnitVec (w m)) (hv : ∀ m, IsUnitVec (v m)) :
    ‖pureT v - slotProd g w (pureT v)‖ ^ 2 =
      1 - (g.map fun m => ∑ c, w m c * v m c).prod ^ 2 := by
  have h1 := (slotProd_isProj hg hw).norm_sq (pureT v)
  rw [norm_pureT hv] at h1
  have h2 : ‖slotProd g w (pureT v)‖ ^ 2 = (g.map fun m => ∑ c, w m c * v m c).prod ^ 2 := by
    rw [slotProd_pureT hg, norm_smul, norm_pureT (repl_isUnitVec hw hv), mul_one,
      Real.norm_eq_abs, sq_abs]
  linarith

/-- **The double defect.** For two disjoint groups, the complements of the two projections map a
pure tensor of unit vectors to a tensor of squared norm `(1 − θ₁²)(1 − θ₂²)`. -/
lemma norm_sq_double_defect {g₁ g₂ : List M} (h₁ : g₁.Nodup) (h₂ : g₂.Nodup)
    (hd : ∀ m ∈ g₁, m ∉ g₂) {w v : M → Fin n → ℝ} (hw₁ : ∀ m ∈ g₁, IsUnitVec (w m))
    (hw₂ : ∀ m ∈ g₂, IsUnitVec (w m)) (hv : ∀ m, IsUnitVec (v m)) :
    ‖(1 - slotProd g₁ w) ((1 - slotProd g₂ w) (pureT v))‖ ^ 2 =
      (1 - (g₁.map fun m => ∑ c, w m c * v m c).prod ^ 2) *
        (1 - (g₂.map fun m => ∑ c, w m c * v m c).prod ^ 2) := by
  obtain ⟨θ₁, hθ₁⟩ : ∃ θ₁ : ℝ, θ₁ = (g₁.map fun m => ∑ c, w m c * v m c).prod := ⟨_, rfl⟩
  obtain ⟨θ₂, hθ₂⟩ : ∃ θ₂ : ℝ, θ₂ = (g₂.map fun m => ∑ c, w m c * v m c).prod := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z : Ten M n, Z = pureT v - slotProd g₂ w (pureT v) := ⟨_, rfl⟩
  have hZn : ‖Z‖ ^ 2 = 1 - θ₂ ^ 2 := by rw [hZ, hθ₂]; exact norm_sq_defect h₂ hw₂ hv
  have hθ₂' : (g₂.map fun m => ∑ c, w m c * repl g₁ w v m c).prod = θ₂ := by
    rw [hθ₂]
    congr 1
    refine List.map_congr_left fun m hm => ?_
    rw [repl_of_notMem w v (fun h => hd m h hm)]
  have hRZ : slotProd g₁ w Z =
      θ₁ • (pureT (repl g₁ w v) - slotProd g₂ w (pureT (repl g₁ w v))) := by
    rw [hZ, map_sub, slotProd_comm hd, slotProd_pureT h₁, ← hθ₁, map_smul, smul_sub]
  have hRZn : ‖slotProd g₁ w Z‖ ^ 2 = θ₁ ^ 2 * (1 - θ₂ ^ 2) := by
    rw [hRZ, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      norm_sq_defect h₂ hw₂ (repl_isUnitVec hw₁ hv), hθ₂']
  have h3 := (slotProd_isProj h₁ hw₁).norm_sq Z
  have e : (1 - slotProd g₁ w) ((1 - slotProd g₂ w) (pureT v)) = Z - slotProd g₁ w Z := by
    rw [hZ]
    simp [LinearMap.sub_apply]
  rw [e, ← hθ₁, ← hθ₂]
  nlinarith

end SampQueryLB.Dev.Tensor

end

-- ==================== P2M.SampQueryLB.Tensor.Angle ====================

section

/-!
# The angle between two families of tensors, from disjoint groups of slots

The combinatorial core of Lemmas A.1 and A.2 of Zhou, Suzuki, arXiv:2611.05813 (pp. 90–92), for
tensors over an arbitrary finite set of slots. There are two families of points, indexed by `IA`
and `IB`, with unit vectors `a x m` and `b y m` at the slots. Every pair
`((y, ν), (x, ν'))` in `(IB × Fin 2) × (IA × Fin 2)` is given a list of slots `ch (y, ν) (x, ν')`, the
lists being pairwise disjoint; `grp ch (y, ν)` is the union over `(x, ν')`. Suppose

* `Y` is a combination of tensors annihilated by the complements of the projections onto
  `⊗ b y` in the two groups of some `y`,
* `X` is a combination of tensors annihilated, inside every group, by the complements of the
  projections onto `⊗ a x` in the two lists of some `x`,
* `Π_{m ∈ ch g h} |⟨a x m, b y m⟩| ≤ α'` for every pair.

Then `⟨X, Y⟩² ≤ (2 |IB|)(2 |IA|) α'² ‖X‖² ‖Y‖²`.
-/

open scoped RealInnerProductSpace

namespace SampQueryLB.Dev.Tensor

variable {M : Type*} [Fintype M] [DecidableEq M] {n : ℕ}
  {IA IB : Type*} [Fintype IA] [DecidableEq IA] [Fintype IB] [DecidableEq IB]

/-- The group of `g`: the union of its lists. -/
noncomputable def grp (ch : IB × Fin 2 → IA × Fin 2 → List M) (g : IB × Fin 2) : List M :=
  (Finset.univ : Finset (IA × Fin 2)).toList.flatMap (ch g)

omit [Fintype M] [DecidableEq M] [DecidableEq IA] [Fintype IB] [DecidableEq IB] in
lemma mem_grp (ch : IB × Fin 2 → IA × Fin 2 → List M) (g : IB × Fin 2) (m : M) :
    m ∈ grp ch g ↔ ∃ h, m ∈ ch g h := by
  simp [grp, List.mem_flatMap]

omit [Fintype M] [DecidableEq M] [DecidableEq IA] [Fintype IB] [DecidableEq IB] in
lemma nodup_grp {ch : IB × Fin 2 → IA × Fin 2 → List M} (hnd : ∀ g h, (ch g h).Nodup)
    (hdisj : ∀ g h g' h', (g, h) ≠ (g', h') → ∀ m ∈ ch g h, m ∉ ch g' h') (g : IB × Fin 2) :
    (grp ch g).Nodup := by
  unfold grp
  rw [List.nodup_flatMap]
  refine ⟨fun h _ => hnd g h, (Finset.nodup_toList _).pairwise_of_forall_ne ?_⟩
  intro h _ h' _ hne m hm hm'
  exact hdisj g h g h' (fun e => hne (Prod.ext_iff.1 e).2) m hm hm'

/-- **The angle estimate for slot groups.** -/
theorem slot_angle (a : IA → M → Fin n → ℝ) (b : IB → M → Fin n → ℝ)
    (ch : IB × Fin 2 → IA × Fin 2 → List M) (hnd : ∀ g h, (ch g h).Nodup)
    (hdisj : ∀ g h g' h', (g, h) ≠ (g', h') → ∀ m ∈ ch g h, m ∉ ch g' h')
    (ha : ∀ g h, ∀ m ∈ ch g h, IsUnitVec (a h.1 m))
    (hb : ∀ g h, ∀ m ∈ ch g h, IsUnitVec (b g.1 m)) {α' : ℝ}
    (hdecay : ∀ g h, ((ch g h).map fun m => |∑ c, a h.1 m c * b g.1 m c|).prod ≤ α')
    (X Y : Ten M n)
    (hY : Y ∈ Submodule.span ℝ {Z : Ten M n | ∃ y : IB,
      (1 - slotProd (grp ch (y, 0)) (b y)) ((1 - slotProd (grp ch (y, 1)) (b y)) Z) = 0})
    (hX : X ∈ Submodule.span ℝ {Z : Ten M n | ∃ x : IA, ∀ g : IB × Fin 2,
      (1 - slotProd (ch g (x, 0)) (a x)) ((1 - slotProd (ch g (x, 1)) (a x)) Z) = 0}) :
    ⟪X, Y⟫ ^ 2 ≤ ((2 * Fintype.card IB : ℕ) : ℝ) * ((2 * Fintype.card IA : ℕ) : ℝ) * α' ^ 2 *
      ‖X‖ ^ 2 * ‖Y‖ ^ 2 := by
  have hgn := nodup_grp hnd hdisj
  have hbg : ∀ g : IB × Fin 2, ∀ m ∈ grp ch g, IsUnitVec (b g.1 m) := by
    intro g m hm
    obtain ⟨h, hh⟩ := (mem_grp ch g m).1 hm
    exact hb g h m hh
  -- the two lists of indices
  have hgs : ∀ g : IB × Fin 2, g ∈ (Finset.univ : Finset (IB × Fin 2)).toList :=
    fun g => Finset.mem_toList.2 (Finset.mem_univ g)
  have hhs : ∀ h : IA × Fin 2, h ∈ (Finset.univ : Finset (IA × Fin 2)).toList :=
    fun h => Finset.mem_toList.2 (Finset.mem_univ h)
  refine two_level (Finset.univ : Finset (IB × Fin 2)).toList
    (fun g => slotProd (grp ch g) (b g.1))
    (fun g => (Finset.univ : Finset (IA × Fin 2)).toList.map
      fun h => slotProd (ch g h) (a h.1)) ?_ ?_ ?_ ?_ ?_ X Y ?_ ?_
  · exact fun g _ => slotProd_isProj (hgn g) (hbg g)
  · intro g _ S hS
    obtain ⟨h, _, rfl⟩ := List.mem_map.1 hS
    exact slotProd_isProj (hnd g h) (ha g h)
  · intro g _ S hS W
    obtain ⟨h, _, rfl⟩ := List.mem_map.1 hS
    have hfix : ∀ m ∈ ch g h, slotOp m (b g.1 m) (b g.1 m) (slotProd (grp ch g) (b g.1) W) =
        slotProd (grp ch g) (b g.1) W := fun m hm =>
      slotOp_slotProd_fix ((mem_grp ch g m).2 ⟨h, hm⟩) (hb g h m hm) W
    rw [norm_slotProd_of_fix (hnd g h) (ha g h) (hb g h) _ hfix]
    exact mul_le_mul_of_nonneg_right (hdecay g h) (norm_nonneg _)
  · intro g _
    rw [List.length_map, Finset.length_toList, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, mul_comm]
  · rw [Finset.length_toList, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, mul_comm]
  · -- `Y` is annihilated by the complements of the group projections
    have hcomm : ∀ g ∈ (Finset.univ : Finset (IB × Fin 2)).toList,
        ∀ g' ∈ (Finset.univ : Finset (IB × Fin 2)).toList,
        Commute (slotProd (n := n) (grp ch g) (b g.1)) (slotProd (grp ch g') (b g'.1)) := by
      intro g _ g' _
      by_cases hgg : g = g'
      · rw [hgg]
      · refine slotProd_commute ?_ _ _
        intro m hm hm'
        obtain ⟨h, hh⟩ := (mem_grp ch g m).1 hm
        obtain ⟨h', hh'⟩ := (mem_grp ch g' m).1 hm'
        exact hdisj g h g' h' (fun e => hgg (Prod.ext_iff.1 e).1) m hh hh'
    have hle : Submodule.span ℝ {Z : Ten M n | ∃ y : IB,
        (1 - slotProd (grp ch (y, 0)) (b y)) ((1 - slotProd (grp ch (y, 1)) (b y)) Z) = 0} ≤
        LinearMap.ker (killOp ((Finset.univ : Finset (IB × Fin 2)).toList.map
          fun g => slotProd (grp ch g) (b g.1))) := by
      rw [Submodule.span_le]
      rintro Z ⟨y, hZ⟩
      exact killOp_map_eq_zero _ (fun g => slotProd (grp ch g) (b g.1)) hcomm
        (hgs (y, 0)) (hgs (y, 1)) (by simp) Z hZ
    exact hle hY
  · -- `X` is annihilated, in every group, by the complements of the projections of its lists
    intro g _
    have hcomm : ∀ h ∈ (Finset.univ : Finset (IA × Fin 2)).toList,
        ∀ h' ∈ (Finset.univ : Finset (IA × Fin 2)).toList,
        Commute (slotProd (n := n) (ch g h) (a h.1)) (slotProd (ch g h') (a h'.1)) := by
      intro h _ h' _
      by_cases hhh : h = h'
      · rw [hhh]
      · exact slotProd_commute
          (fun m hm hm' => hdisj g h g h' (fun e => hhh (Prod.ext_iff.1 e).2) m hm hm') _ _
    have hle : Submodule.span ℝ {Z : Ten M n | ∃ x : IA, ∀ g : IB × Fin 2,
        (1 - slotProd (ch g (x, 0)) (a x)) ((1 - slotProd (ch g (x, 1)) (a x)) Z) = 0} ≤
        LinearMap.ker (killOp ((Finset.univ : Finset (IA × Fin 2)).toList.map
          fun h => slotProd (ch g h) (a h.1))) := by
      rw [Submodule.span_le]
      rintro Z ⟨x, hZ⟩
      exact killOp_map_eq_zero _ (fun h => slotProd (ch g h) (a h.1)) hcomm
        (hhs (x, 0)) (hhs (x, 1)) (by simp) Z (hZ g)
    exact hle hX

end SampQueryLB.Dev.Tensor

end

-- ==================== P2M.SampQueryLB.Tensor.Levels ====================

section

/-!
# The levels of the slots, and disjoint chunks of slots

Zhou, Suzuki, arXiv:2611.05813, §4.1: the tensor `ψ_j` has `S_j = Σ_{k ≤ h−j} K^k` slots, the first
one carrying the direction of block `j`, the next `K` that of block `j+1`, and so on. With
`sig K k = Σ_{l < k} K^l`, slot `r` has level `k` exactly when `sig K k ≤ r < sig K (k+1)`
(`slotLevel_sig_add`, `slotLevel_le`).

For `j < i`, `p ≥ 4` and `(t s) k' ≤ K`, the tensor `ψ_j^{⊗p}` contains `4 t s` pairwise disjoint
chunks of slots, each with `k' K^{l'}` slots of level `i + l'` for every `l' ≤ h − i`
(`chunkSlot`); this is the room used in the proof of Lemma 5.8 (p. 43), where the tensor contains
`ψ_i^{⊗N}` with `N = p K^{i−j} ≥ 4K`.
-/

namespace SampQueryLB.Dev.Tensor

open SampQueryLB.WarmSLC

/-- `sig K k = Σ_{l < k} K^l`: the first slot of level `k`. -/
def sig (K k : ℕ) : ℕ := ∑ l ∈ Finset.range k, K ^ l

lemma sig_succ (K k : ℕ) : sig K (k + 1) = sig K k + K ^ k := Finset.sum_range_succ _ _

lemma sig_mono (K : ℕ) {k k' : ℕ} (h : k ≤ k') : sig K k ≤ sig K k' :=
  Finset.sum_le_sum_of_subset (Finset.range_mono h)

lemma le_sig {K : ℕ} (hK : 1 ≤ K) (k : ℕ) : k ≤ sig K k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rw [sig_succ]
    have : 1 ≤ K ^ k := Nat.one_le_pow _ _ hK
    omega

/-- Slot `sig K k + c` with `c < K^k` has level `k`. -/
lemma slotLevel_sig_add {K : ℕ} (hK : 1 ≤ K) (k c : ℕ) (hc : c < K ^ k) :
    slotLevel K (sig K k + c) = k := by
  unfold slotLevel
  have h : (Finset.range (sig K k + c + 1)).filter
      (fun k' => ∑ l ∈ Finset.range (k' + 1), K ^ l ≤ sig K k + c) = Finset.range k := by
    ext k'
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨_, h⟩
      have h' : sig K (k' + 1) ≤ sig K k + c := h
      by_contra hk
      have h1 : sig K (k + 1) ≤ sig K (k' + 1) := sig_mono K (by omega)
      rw [sig_succ] at h1
      omega
    · intro hk
      refine ⟨?_, ?_⟩
      · have := le_sig hK k
        omega
      · have h1 : sig K (k' + 1) ≤ sig K k := sig_mono K (by omega)
        exact h1.trans (Nat.le_add_right _ _)
  rw [h, Finset.card_range]

/-- A slot before `sig K (k+1)` has level at most `k`. -/
lemma slotLevel_le {K : ℕ} (k r : ℕ) (hr : r < sig K (k + 1)) : slotLevel K r ≤ k := by
  unfold slotLevel
  have h : (Finset.range (r + 1)).filter (fun k' => ∑ l ∈ Finset.range (k' + 1), K ^ l ≤ r) ⊆
      Finset.range k := by
    intro k' hk'
    rw [Finset.mem_filter] at hk'
    have h' : sig K (k' + 1) ≤ r := hk'.2
    rw [Finset.mem_range]
    by_contra hk
    have h1 : sig K (k + 1) ≤ sig K (k' + 1) := sig_mono K (by omega)
    omega
  calc _ ≤ (Finset.range k).card := Finset.card_le_card h
    _ = k := Finset.card_range k

lemma S_eq_sig (n : ℕ) (j : Lvl n) : S n j = sig (KK n) (hh n - j + 1) := rfl

lemma one_le_KK (n : ℕ) : 1 ≤ KK n := by
  unfold KK QQ
  exact Nat.one_le_pow _ _ (Nat.one_le_two_pow)

lemma S_pos (n : ℕ) (j : Lvl n) : 0 < S n j := by
  rw [S_eq_sig]
  have := le_sig (one_le_KK n) (hh n - j + 1)
  omega

lemma four_le_deg {n : ℕ} (p : Deg n) : 4 ≤ p.1 := by
  have h := p.2
  unfold degs at h
  rw [Finset.mem_filter] at h
  exact h.2.1

/-- The level of a slot of `ψ_j^{⊗p}`. -/
noncomputable def lvl {n : ℕ} (j : Lvl n) (p : Deg n) (m : Fin (p.1 * S n j)) : ℕ :=
  (j : ℕ) + slotLevel (KK n) ((m : ℕ) % S n j)

lemma lvl_le {n : ℕ} (j : Lvl n) (p : Deg n) (m : Fin (p.1 * S n j)) : lvl j p m ≤ hh n := by
  unfold lvl
  have h1 : (m : ℕ) % S n j < sig (KK n) (hh n - j + 1) := by
    rw [← S_eq_sig]
    exact Nat.mod_lt _ (S_pos n j)
  have h2 := slotLevel_le (hh n - j) _ h1
  have h3 : (j : ℕ) ≤ hh n := Nat.lt_succ_iff.1 j.2
  omega

lemma le_lvl {n : ℕ} (j : Lvl n) (p : Deg n) (m : Fin (p.1 * S n j)) : (j : ℕ) ≤ lvl j p m :=
  Nat.le_add_right _ _

/-! ## Chunks -/

section Chunks

variable {n : ℕ} {i j : Lvl n} (hji : j < i) (p : Deg n) {ts k' : ℕ} (hk : ts * k' ≤ KK n)

/-- The index set of one chunk: for each `l' ≤ h − i`, `k' K^{l'}` positions. -/
abbrev ChunkIdx (n : ℕ) (i : Lvl n) (k' : ℕ) := Σ l' : Fin (hh n - i + 1), Fin (k' * KK n ^ (l' : ℕ))

/-- The position inside one copy of `ψ_j` of an element of chunk `q`. -/
noncomputable def chunkPos (n : ℕ) (i j : Lvl n) {k' : ℕ} (q : ℕ) (z : ChunkIdx n i k') : ℕ :=
  sig (KK n) ((i : ℕ) - j + z.1) + (q * (k' * KK n ^ (z.1 : ℕ)) + z.2)

include hji hk in
lemma chunkPos_lt_pow {q : ℕ} (hq : q < ts) (z : ChunkIdx n i k') :
    q * (k' * KK n ^ (z.1 : ℕ)) + z.2 < KK n ^ ((i : ℕ) - j + z.1) := by
  have hK := one_le_KK n
  have hji' : (j : ℕ) < i := hji
  have h1 : (z.2 : ℕ) < k' * KK n ^ (z.1 : ℕ) := z.2.2
  have h2 : q * (k' * KK n ^ (z.1 : ℕ)) + z.2 < ts * (k' * KK n ^ (z.1 : ℕ)) := by
    calc q * (k' * KK n ^ (z.1 : ℕ)) + z.2 < q * (k' * KK n ^ (z.1 : ℕ)) + k' * KK n ^ (z.1 : ℕ) :=
          Nat.add_lt_add_left h1 _
      _ = (q + 1) * (k' * KK n ^ (z.1 : ℕ)) := by ring
      _ ≤ ts * (k' * KK n ^ (z.1 : ℕ)) := Nat.mul_le_mul_right _ hq
  have h3 : ts * (k' * KK n ^ (z.1 : ℕ)) ≤ KK n ^ ((i : ℕ) - j + z.1) := by
    calc ts * (k' * KK n ^ (z.1 : ℕ)) = ts * k' * KK n ^ (z.1 : ℕ) := by ring
      _ ≤ KK n * KK n ^ (z.1 : ℕ) := Nat.mul_le_mul_right _ hk
      _ ≤ KK n ^ ((i : ℕ) - j) * KK n ^ (z.1 : ℕ) :=
          Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) _)
      _ = KK n ^ ((i : ℕ) - j + z.1) := (pow_add _ _ _).symm
  omega

include hji hk in
lemma chunkPos_lt {q : ℕ} (hq : q < ts) (z : ChunkIdx n i k') : chunkPos n i j q z < S n j := by
  have h1 := chunkPos_lt_pow hji hk hq z
  have h2 : sig (KK n) ((i : ℕ) - j + z.1 + 1) ≤ sig (KK n) (hh n - j + 1) := by
    refine sig_mono _ ?_
    have h3 : (z.1 : ℕ) < hh n - i + 1 := z.1.2
    have h4 : (j : ℕ) < i := hji
    have h5 : (i : ℕ) ≤ hh n := Nat.lt_succ_iff.1 i.2
    omega
  rw [sig_succ] at h2
  rw [S_eq_sig]
  unfold chunkPos
  omega

include hji hk in
lemma slotLevel_chunkPos {q : ℕ} (hq : q < ts) (z : ChunkIdx n i k') :
    slotLevel (KK n) (chunkPos n i j q z) = (i : ℕ) - j + z.1 :=
  slotLevel_sig_add (one_le_KK n) _ _ (chunkPos_lt_pow hji hk hq z)

/-- The slot of `ψ_j^{⊗p}` in copy `e < 4`, chunk `q`, at the index `z`. -/
noncomputable def chunkSlot (e : Fin (2 * 2)) (q : Fin ts) (z : ChunkIdx n i k') : Fin (p.1 * S n j) :=
  ⟨(e : ℕ) * S n j + chunkPos n i j q z, by
    have h1 := chunkPos_lt hji hk q.2 z
    have h2 : ((e : ℕ) + 1) * S n j ≤ p.1 * S n j :=
      Nat.mul_le_mul_right _ (by have := e.2; have := four_le_deg p; omega)
    have h3 : ((e : ℕ) + 1) * S n j = (e : ℕ) * S n j + S n j := by ring
    omega⟩

lemma chunkSlot_mod (e : Fin (2 * 2)) (q : Fin ts) (z : ChunkIdx n i k') :
    ((chunkSlot hji p hk e q z : Fin (p.1 * S n j)) : ℕ) % S n j = chunkPos n i j q z := by
  show ((e : ℕ) * S n j + chunkPos n i j q z) % S n j = _
  rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (chunkPos_lt hji hk q.2 z)]

lemma chunkSlot_div (e : Fin (2 * 2)) (q : Fin ts) (z : ChunkIdx n i k') :
    ((chunkSlot hji p hk e q z : Fin (p.1 * S n j)) : ℕ) / S n j = e := by
  show ((e : ℕ) * S n j + chunkPos n i j q z) / S n j = _
  have h1 := chunkPos_lt hji hk q.2 z
  refine Nat.div_eq_of_lt_le (Nat.le_add_right _ _) ?_
  have h3 : ((e : ℕ) + 1) * S n j = (e : ℕ) * S n j + S n j := by ring
  omega

/-- The level of a chunk slot. -/
lemma lvl_chunkSlot (e : Fin (2 * 2)) (q : Fin ts) (z : ChunkIdx n i k') :
    lvl j p (chunkSlot hji p hk e q z) = (i : ℕ) + z.1 := by
  unfold lvl
  rw [chunkSlot_mod, slotLevel_chunkPos hji hk q.2 z]
  have h4 : (j : ℕ) < i := hji
  omega

/-- Different copies, chunks or indices give different slots. -/
lemma chunkSlot_injective {e e' : Fin (2 * 2)} {q q' : Fin ts} {z z' : ChunkIdx n i k'}
    (h : chunkSlot hji p hk e q z = chunkSlot hji p hk e' q' z') : e = e' ∧ q = q' ∧ z = z' := by
  have hd : (e : ℕ) = e' := by rw [← chunkSlot_div hji p hk e q z, h, chunkSlot_div]
  have hm : chunkPos n i j q z = chunkPos n i j q' z' := by
    rw [← chunkSlot_mod hji p hk e q z, h, chunkSlot_mod]
  have hl : (z.1 : ℕ) = z'.1 := by
    have h1 := slotLevel_chunkPos hji hk q.2 z
    have h2 := slotLevel_chunkPos hji hk q'.2 z'
    rw [hm] at h1
    omega
  obtain ⟨l', c⟩ := z
  obtain ⟨l'', c'⟩ := z'
  have hl' : l' = l'' := Fin.ext hl
  subst hl'
  unfold chunkPos at hm
  have hw : 0 < k' * KK n ^ (l' : ℕ) := lt_of_le_of_lt (Nat.zero_le _) c.2
  have hqc : q.1 * (k' * KK n ^ (l' : ℕ)) + c = q'.1 * (k' * KK n ^ (l' : ℕ)) + c' := by
    simpa using hm
  have hq1 : (q.1 * (k' * KK n ^ (l' : ℕ)) + c) / (k' * KK n ^ (l' : ℕ)) = q.1 := by
    refine Nat.div_eq_of_lt_le (Nat.le_add_right _ _) ?_
    have := c.2
    have h3 : (q.1 + 1) * (k' * KK n ^ (l' : ℕ)) =
        q.1 * (k' * KK n ^ (l' : ℕ)) + k' * KK n ^ (l' : ℕ) := by ring
    omega
  have hq2 : (q'.1 * (k' * KK n ^ (l' : ℕ)) + c') / (k' * KK n ^ (l' : ℕ)) = q'.1 := by
    refine Nat.div_eq_of_lt_le (Nat.le_add_right _ _) ?_
    have := c'.2
    have h3 : (q'.1 + 1) * (k' * KK n ^ (l' : ℕ)) =
        q'.1 * (k' * KK n ^ (l' : ℕ)) + k' * KK n ^ (l' : ℕ) := by ring
    omega
  have hqq : q.1 = q'.1 := by rw [← hq1, hqc, hq2]
  have hcc : (c : ℕ) = c' := by
    rw [hqq] at hqc
    omega
  exact ⟨Fin.ext hd, Fin.ext hqq, by rw [Fin.ext hcc]⟩

end Chunks

end SampQueryLB.Dev.Tensor

end

-- ==================== P2M.SampQueryLB.Tensor.Cutoff ====================

section

/-!
# The radial cutoff vanishes to second order at its zeros

Zhou, Suzuki, arXiv:2611.05813, footnote 2 (p. 24): `χ = 1` on `[0.7, 0.95]`, with support
`[0.65, 1]`. In the proof of Lemma 5.8 (p. 43) the source uses that the cutoff `C_j` is smooth and
nonnegative, so that its gradient vanishes at its zeros. Here the same conclusion is drawn from an
explicit bound: `χ(r) ≤ C (r − r₀)²` whenever `χ(r₀) = 0` (`chiCut_le_sq_of_zero`), which follows
from `e^{−1/t} ≤ 2t²`. No derivative of `χ` is needed.
-/

namespace SampQueryLB.Dev.Tensor

open SampQueryLB.WarmSLC

lemma bumpRho_nonneg (t : ℝ) : 0 ≤ bumpRho t := by
  unfold bumpRho
  split_ifs
  · exact (Real.exp_pos _).le
  · exact le_rfl

lemma bumpRho_of_nonpos {t : ℝ} (h : t ≤ 0) : bumpRho t = 0 := by
  unfold bumpRho
  rw [if_neg (not_lt.2 h)]

lemma bumpRho_pos {t : ℝ} (h : 0 < t) : 0 < bumpRho t := by
  unfold bumpRho
  rw [if_pos h]
  exact Real.exp_pos _

lemma bumpRho_le_sq {t : ℝ} (h : 0 < t) : bumpRho t ≤ 2 * t ^ 2 := by
  unfold bumpRho
  rw [if_pos h]
  have hx : 0 < 1 / t := by positivity
  have h1 := Real.quadratic_le_exp_of_nonneg hx.le
  have h2 : (1 / t) ^ 2 / 2 ≤ Real.exp (1 / t) := by nlinarith [sq_nonneg (1 / t)]
  have h3 : Real.exp (-1 / t) = (Real.exp (1 / t))⁻¹ := by
    rw [← Real.exp_neg]
    congr 1
    ring
  rw [h3, inv_le_comm₀ (Real.exp_pos _) (by positivity)]
  calc (2 * t ^ 2)⁻¹ = (1 / t) ^ 2 / 2 := by
        field_simp
    _ ≤ _ := h2

/-- One factor of `χ`: `G(a) = ϱ(a) / (ϱ(a) + ϱ(1/20 − a))`. -/
noncomputable def Gcut (a : ℝ) : ℝ := bumpRho a / (bumpRho a + bumpRho (1 / 20 - a))

/-- The constant of the quadratic bound. -/
noncomputable def Cg : ℝ := 2 * Real.exp 40

lemma Cg_pos : 0 < Cg := by
  unfold Cg
  positivity

lemma Gcut_nonneg (a : ℝ) : 0 ≤ Gcut a :=
  div_nonneg (bumpRho_nonneg a) (add_nonneg (bumpRho_nonneg a) (bumpRho_nonneg _))

lemma Gcut_le_one (a : ℝ) : Gcut a ≤ 1 :=
  div_le_one_of_le₀ (le_add_of_nonneg_right (bumpRho_nonneg _))
    (add_nonneg (bumpRho_nonneg a) (bumpRho_nonneg _))

lemma Gcut_of_nonpos {a : ℝ} (h : a ≤ 0) : Gcut a = 0 := by
  unfold Gcut
  rw [bumpRho_of_nonpos h, zero_div]

lemma Gcut_pos {a : ℝ} (h : 0 < a) : 0 < Gcut a :=
  div_pos (bumpRho_pos h) (add_pos_of_pos_of_nonneg (bumpRho_pos h) (bumpRho_nonneg _))

lemma Gcut_le_sq {a : ℝ} (h : 0 ≤ a) : Gcut a ≤ Cg * a ^ 2 := by
  have he : (800 : ℝ) ≤ Real.exp 40 := by
    have := Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 40)
    norm_num at this
    linarith
  rcases eq_or_lt_of_le h with h0 | hpos
  · rw [← h0, Gcut_of_nonpos le_rfl]
    simp
  by_cases hbig : (1 : ℝ) / 40 ≤ a
  · have h1 : (1 : ℝ) / 1600 ≤ a ^ 2 := by nlinarith
    have h2 : 1 ≤ Cg * a ^ 2 := by
      unfold Cg
      nlinarith [Real.exp_pos 40]
    exact (Gcut_le_one a).trans h2
  · have hb : (1 : ℝ) / 40 < 1 / 20 - a := by
      have := not_le.1 hbig
      linarith
    have hb0 : 0 < 1 / 20 - a := by linarith
    have hρb : Real.exp (-40) ≤ bumpRho (1 / 20 - a) := by
      unfold bumpRho
      rw [if_pos hb0]
      refine Real.exp_le_exp.2 ?_
      rw [neg_div, neg_le_neg_iff, div_le_iff₀ hb0]
      linarith
    have hden : 0 < bumpRho a + bumpRho (1 / 20 - a) :=
      add_pos_of_pos_of_nonneg (bumpRho_pos hpos) (bumpRho_nonneg _)
    unfold Gcut
    rw [div_le_iff₀ hden]
    have h1 := bumpRho_le_sq hpos
    have h2 : 1 ≤ Real.exp 40 * bumpRho (1 / 20 - a) := by
      have h3 : Real.exp 40 * Real.exp (-40) = 1 := by rw [← Real.exp_add]; simp
      calc (1 : ℝ) = Real.exp 40 * Real.exp (-40) := h3.symm
        _ ≤ Real.exp 40 * bumpRho (1 / 20 - a) :=
            mul_le_mul_of_nonneg_left hρb (Real.exp_pos _).le
    have h4 : 0 ≤ a ^ 2 := sq_nonneg a
    have h5 : 0 ≤ Cg * a ^ 2 * bumpRho a :=
      mul_nonneg (mul_nonneg Cg_pos.le h4) (bumpRho_nonneg a)
    calc bumpRho a ≤ 2 * a ^ 2 := h1
      _ ≤ 2 * a ^ 2 * (Real.exp 40 * bumpRho (1 / 20 - a)) := le_mul_of_one_le_right (by positivity) h2
      _ = Cg * a ^ 2 * bumpRho (1 / 20 - a) := by unfold Cg; ring
      _ ≤ Cg * a ^ 2 * (bumpRho a + bumpRho (1 / 20 - a)) := by nlinarith

lemma chiCut_eq (r : ℝ) : chiCut r = Gcut (r - 0.65) * Gcut (1 - r) := by
  have e1 : (0.7 : ℝ) - r = 1 / 20 - (r - 0.65) := by norm_num; ring
  have e2 : r - (0.95 : ℝ) = 1 / 20 - (1 - r) := by norm_num; ring
  unfold chiCut Gcut
  rw [e1, e2]

lemma chiCut_nonneg (r : ℝ) : 0 ≤ chiCut r := by
  rw [chiCut_eq]
  exact mul_nonneg (Gcut_nonneg _) (Gcut_nonneg _)

lemma chiCut_le_one (r : ℝ) : chiCut r ≤ 1 := by
  rw [chiCut_eq]
  exact mul_le_one₀ (Gcut_le_one _) (Gcut_nonneg _) (Gcut_le_one _)

lemma chiCut_of_le {r : ℝ} (h : r ≤ 0.65) : chiCut r = 0 := by
  rw [chiCut_eq, Gcut_of_nonpos (by linarith), zero_mul]

/-- `χ(r) ≤ C (r − r₀)²` at a zero `r₀` of `χ`. -/
lemma chiCut_le_sq_of_zero {r₀ r : ℝ} (h0 : chiCut r₀ = 0) : chiCut r ≤ Cg * (r - r₀) ^ 2 := by
  rw [chiCut_eq] at h0
  have hCg := Cg_pos
  rcases mul_eq_zero.1 h0 with h | h
  · have hr0 : r₀ ≤ 0.65 := by
      by_contra hc
      exact (Gcut_pos (by linarith : (0 : ℝ) < r₀ - 0.65)).ne' h
    have h1 : chiCut r ≤ Gcut (r - 0.65) := by
      rw [chiCut_eq]
      exact mul_le_of_le_one_right (Gcut_nonneg _) (Gcut_le_one _)
    by_cases hr : r - 0.65 ≤ 0
    · rw [Gcut_of_nonpos hr] at h1
      exact h1.trans (by positivity)
    · have hr' : 0 ≤ r - 0.65 := (not_le.1 hr).le
      have h2 : (r - 0.65) ^ 2 ≤ (r - r₀) ^ 2 := pow_le_pow_left₀ hr' (by linarith) 2
      exact h1.trans ((Gcut_le_sq hr').trans (mul_le_mul_of_nonneg_left h2 hCg.le))
  · have hr0 : 1 ≤ r₀ := by
      by_contra hc
      exact (Gcut_pos (by linarith : (0 : ℝ) < 1 - r₀)).ne' h
    have h1 : chiCut r ≤ Gcut (1 - r) := by
      rw [chiCut_eq]
      exact mul_le_of_le_one_left (Gcut_nonneg _) (Gcut_le_one _)
    by_cases hr : 1 - r ≤ 0
    · rw [Gcut_of_nonpos hr] at h1
      exact h1.trans (by positivity)
    · have hr' : 0 ≤ 1 - r := (not_le.1 hr).le
      have h2 : (1 - r) ^ 2 ≤ (r - r₀) ^ 2 := by
        have h3 : (1 - r) ^ 2 ≤ (r₀ - r) ^ 2 := pow_le_pow_left₀ hr' (by linarith) 2
        have h4 : (r₀ - r) ^ 2 = (r - r₀) ^ 2 := by ring
        rw [← h4]
        exact h3
      exact h1.trans ((Gcut_le_sq hr').trans (mul_le_mul_of_nonneg_left h2 hCg.le))

end SampQueryLB.Dev.Tensor

end

-- ==================== P2M.SampQueryLB.Tensor.Feat ====================

section

/-!
# The features as pure tensors

Zhou, Suzuki, arXiv:2611.05813, §4.1 (15)–(16): the feature `Φ_{j,p}(x) = √n a_{j,p} C_j(x)
ψ_j(x)^{⊗p}` lives in block `(j, p)` of the coefficient space, where it is a multiple of the pure
tensor whose slot `m` carries the direction of the block of `x` at the level of `m`
(`blockProj_feat_self`).

* `quad_vanish`: if `‖Λ (T y')‖ ≤ C ‖y' − y‖²` near `y` for a continuous linear `Λ`, then `Λ`
  annihilates `T y` and every `D_v T (y)` (the derivative being `0` by convention when `T` is not
  differentiable at `y`). This replaces explicit formulas for the derivatives of the features.
* `feat_zero_of_Ccut`: at a zero of the cutoff, the feature and its derivatives vanish
  (first step of the proof of Lemma 5.8, p. 43).
-/

open scoped RealInnerProductSpace

namespace SampQueryLB.Dev.Tensor

open SampQueryLB.WarmSLC OAI.LogConcaveSampling

/-! ## Sums in Euclidean spaces -/

lemma inner_eq_sum {ι : Type*} [Fintype ι] (x y : EuclideanSpace ℝ ι) :
    ⟪x, y⟫ = ∑ k, x k * y k := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [mul_comm]

lemma norm_sq_eq_sum {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    ‖x‖ ^ 2 = ∑ k, x k * x k := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_sum]

lemma inner_eq_of_unit {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {u v : F}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) : ⟪u, v⟫ = 1 - ‖v - u‖ ^ 2 / 2 := by
  have h := norm_sub_sq_real v u
  rw [hu, hv, real_inner_comm] at h
  linarith

lemma norm_normalize_sub_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {u v : F}
    (hu : u ≠ 0) (hv : v ≠ 0) : ‖‖v‖⁻¹ • v - ‖u‖⁻¹ • u‖ ≤ 2 * ‖v - u‖ / ‖u‖ := by
  have hun : 0 < ‖u‖ := norm_pos_iff.2 hu
  have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv
  have e : ‖v‖⁻¹ • v - ‖u‖⁻¹ • u = ‖u‖⁻¹ • (v - u) + (‖v‖⁻¹ - ‖u‖⁻¹) • v := by
    rw [smul_sub, sub_smul]
    abel
  have h1 : ‖(‖v‖⁻¹ - ‖u‖⁻¹) • v‖ ≤ ‖v - u‖ / ‖u‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have e2 : ‖v‖⁻¹ - ‖u‖⁻¹ = (‖u‖ - ‖v‖) / (‖v‖ * ‖u‖) := inv_sub_inv hvn.ne' hun.ne'
    have h3 : |‖u‖ - ‖v‖| ≤ ‖v - u‖ := by
      rw [abs_sub_comm]
      exact abs_norm_sub_norm_le v u
    rw [e2, abs_div, abs_of_pos (mul_pos hvn hun), div_mul_eq_mul_div,
      div_le_div_iff₀ (mul_pos hvn hun) hun]
    nlinarith [mul_le_mul_of_nonneg_right h3 (mul_pos hvn hun).le]
  have h2 : ‖‖u‖⁻¹ • (v - u)‖ = ‖v - u‖ / ‖u‖ := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_eq_div]
  rw [e]
  calc ‖‖u‖⁻¹ • (v - u) + (‖v‖⁻¹ - ‖u‖⁻¹) • v‖
      ≤ ‖‖u‖⁻¹ • (v - u)‖ + ‖(‖v‖⁻¹ - ‖u‖⁻¹) • v‖ := norm_add_le _ _
    _ ≤ ‖v - u‖ / ‖u‖ + ‖v - u‖ / ‖u‖ := by rw [h2]; linarith
    _ = 2 * ‖v - u‖ / ‖u‖ := by ring

variable {n : ℕ}

/-! ## Blocks and directions -/

lemma blk_apply (x : Point (dn n)) (l : Lvl n) (a : Fin n) :
    blk x l a = x (finProdFinEquiv (l, a)) := rfl

lemma blk_sub (x y : Point (dn n)) (l : Lvl n) : blk (x - y) l = blk x l - blk y l := by
  ext a
  show (x - y) (finProdFinEquiv (l, a)) = x (finProdFinEquiv (l, a)) - y (finProdFinEquiv (l, a))
  rfl

lemma norm_blk_le (x : Point (dn n)) (l : Lvl n) : ‖blk x l‖ ≤ ‖x‖ := by
  have h : ‖blk x l‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [norm_sq_eq_sum, norm_sq_eq_sum]
    have h1 : ∑ k : Fin (dn n), x k * x k =
        ∑ q : Lvl n × Fin n, x (finProdFinEquiv q) * x (finProdFinEquiv q) :=
      (Equiv.sum_comp finProdFinEquiv (fun k : Fin ((hh n + 1) * n) => x k * x k)).symm
    rw [h1, Fintype.sum_prod_type]
    exact Finset.single_le_sum
      (f := fun l' : Lvl n => ∑ a, x (finProdFinEquiv (l', a)) * x (finProdFinEquiv (l', a)))
      (fun l' _ => Finset.sum_nonneg fun a _ => mul_self_nonneg _) (Finset.mem_univ l)
  exact le_of_sq_le_sq h (norm_nonneg _)

lemma norm_blk_sub_le (x y : Point (dn n)) (l : Lvl n) : ‖blk y l - blk x l‖ ≤ ‖y - x‖ := by
  rw [← blk_sub]
  exact norm_blk_le _ _

lemma norm_dir {x : Point (dn n)} {l : Lvl n} (h : blk x l ≠ 0) : ‖dir x l‖ = 1 := by
  unfold dir
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]

lemma norm_dir_le (x : Point (dn n)) (l : Lvl n) : ‖dir x l‖ ≤ 1 := by
  by_cases h : blk x l = 0
  · unfold dir
    rw [h, smul_zero, norm_zero]
    exact zero_le_one
  · exact (norm_dir h).le

lemma norm_dir_sub_le {x y : Point (dn n)} {l : Lvl n} (hx : blk x l ≠ 0) (hy : blk y l ≠ 0) :
    ‖dir y l - dir x l‖ ≤ 2 * ‖y - x‖ / ‖blk x l‖ :=
  (norm_normalize_sub_le hx hy).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (norm_blk_sub_le x y l) zero_le_two) (norm_nonneg _))

/-- The direction of level `l`, as a function of the coordinate. -/
noncomputable def uvec (x : Point (dn n)) (l : ℕ) : Fin n → ℝ := fun c => extendDirs (dir x) l c

lemma uvec_of_lt (x : Point (dn n)) {l : ℕ} (hl : l < hh n + 1) (c : Fin n) :
    uvec x l c = dir x ⟨l, hl⟩ c := by
  unfold uvec extendDirs
  rw [dif_pos hl]

lemma sum_uvec_mul (x y : Point (dn n)) {l : ℕ} (hl : l < hh n + 1) :
    ∑ c, uvec x l c * uvec y l c = ⟪dir x ⟨l, hl⟩, dir y ⟨l, hl⟩⟫ := by
  rw [inner_eq_sum]
  exact Finset.sum_congr rfl fun c _ => by rw [uvec_of_lt x hl, uvec_of_lt y hl]

lemma uvec_isUnitVec (x : Point (dn n)) {l : ℕ} (hl : l < hh n + 1) (hx : blk x ⟨l, hl⟩ ≠ 0) :
    IsUnitVec (uvec x l) := by
  unfold IsUnitVec
  rw [sum_uvec_mul x x hl, real_inner_self_eq_norm_sq, norm_dir hx, one_pow]

lemma sum_uvec_sq_le (x : Point (dn n)) (l : ℕ) : ∑ c, uvec x l c * uvec x l c ≤ 1 := by
  by_cases hl : l < hh n + 1
  · rw [sum_uvec_mul x x hl, real_inner_self_eq_norm_sq]
    exact pow_le_one₀ (norm_nonneg _) (norm_dir_le _ _)
  · have h : ∀ c, uvec x l c = 0 := fun c => by
      unfold uvec extendDirs
      rw [dif_neg hl]
      rfl
    simp [h]

/-! ## The blocks of the coefficient space -/

/-- The component of a coefficient vector in block `(j, p)`. -/
noncomputable def blockProj (j : Lvl n) (p : Deg n) :
    Coef n →ₗ[ℝ] Ten (Fin (p.1 * S n j)) n where
  toFun X := WithLp.toLp 2 fun ι => X ⟨(j, p), ι⟩
  map_add' X Y := by
    ext ι
    simp
  map_smul' r X := by
    ext ι
    simp

lemma blockProj_apply (j : Lvl n) (p : Deg n) (X : Coef n) (ι : Fin (p.1 * S n j) → Fin n) :
    blockProj j p X ι = X ⟨(j, p), ι⟩ := rfl

/-- The directions carried by the slots of block `(j, p)` at the point `x`. -/
noncomputable def vfield (j : Lvl n) (p : Deg n) (x : Point (dn n)) :
    Fin (p.1 * S n j) → Fin n → ℝ := fun m => uvec x (lvl j p m)

/-- In its own block the feature is a multiple of a pure tensor. -/
lemma blockProj_feat_self (j : Lvl n) (p : Deg n) (x : Point (dn n)) :
    blockProj j p (feat j p x) =
      (Real.sqrt n * aa n j p * Ccut j x) • pureT (vfield j p x) := by
  ext ι
  rw [blockProj_apply, PiLp.smul_apply, smul_eq_mul, pureT_apply]
  simp [feat, tensorPow, vfield, uvec, lvl]

lemma blockProj_feat_ne {j j' : Lvl n} {p p' : Deg n} (h : (j', p') ≠ (j, p))
    (x : Point (dn n)) : blockProj j' p' (feat j p x) = 0 := by
  ext ι
  rw [blockProj_apply]
  simp [feat, h]

lemma inner_eq_sum_blocks (X Y : Coef n) :
    ⟪X, Y⟫ = ∑ b : Lvl n × Deg n, ⟪blockProj b.1 b.2 X, blockProj b.1 b.2 Y⟫ := by
  rw [inner_eq_sum, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [inner_ten]
  rfl

lemma norm_sq_eq_sum_blocks (X : Coef n) :
    ‖X‖ ^ 2 = ∑ b : Lvl n × Deg n, ‖blockProj b.1 b.2 X‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_sum_blocks]
  exact Finset.sum_congr rfl fun b _ => real_inner_self_eq_norm_sq _

lemma norm_pureT_le_one {M : Type*} [Fintype M] [DecidableEq M] {v : M → Fin n → ℝ}
    (hv : ∀ m, ∑ c, v m c * v m c ≤ 1) : ‖pureT v‖ ≤ 1 := by
  have h : ‖pureT v‖ ^ 2 ≤ 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_pureT]
    exact Finset.prod_le_one (fun m _ => Finset.sum_nonneg fun c _ => mul_self_nonneg _)
      (fun m _ => hv m)
  have h0 := norm_nonneg (pureT v)
  nlinarith

lemma norm_feat_le (j : Lvl n) (p : Deg n) (x : Point (dn n)) :
    ‖feat j p x‖ ≤ Real.sqrt n * |aa n j p| * |Ccut j x| := by
  have h1 : ‖feat j p x‖ ^ 2 = ‖blockProj j p (feat j p x)‖ ^ 2 := by
    rw [norm_sq_eq_sum_blocks]
    refine Finset.sum_eq_single (j, p) (fun b _ hb => ?_) (fun h => absurd (Finset.mem_univ _) h)
    rw [blockProj_feat_ne (j' := b.1) (p' := b.2) hb, norm_zero]
    simp
  have h2 : ‖blockProj j p (feat j p x)‖ ≤ Real.sqrt n * |aa n j p| * |Ccut j x| := by
    rw [blockProj_feat_self, norm_smul, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_of_le_one_right (by positivity)
      (norm_pureT_le_one fun m => sum_uvec_sq_le x _)
  have h3 : ‖feat j p x‖ ^ 2 ≤ (Real.sqrt n * |aa n j p| * |Ccut j x|) ^ 2 := by
    rw [h1]
    exact pow_le_pow_left₀ (norm_nonneg _) h2 2
  exact le_of_sq_le_sq h3 (by positivity)

/-! ## The cutoff `C_j` -/

lemma Ccut_nonneg (j : Lvl n) (x : Point (dn n)) : 0 ≤ Ccut j x :=
  Finset.prod_nonneg fun _ _ => chiCut_nonneg _

lemma Ccut_le_factor (j : Lvl n) (x : Point (dn n)) {l : Lvl n} (hl : j ≤ l) :
    Ccut j x ≤ chiCut (‖blk x l‖ / Real.sqrt n) := by
  unfold Ccut
  have hm : l ∈ Finset.univ.filter (fun l' : Lvl n => j ≤ l') := by simp [hl]
  rw [← Finset.mul_prod_erase _ _ hm]
  exact mul_le_of_le_one_right (chiCut_nonneg _)
    (Finset.prod_le_one (fun _ _ => chiCut_nonneg _) (fun _ _ => chiCut_le_one _))

lemma factor_ne_zero_of_Ccut_ne {j : Lvl n} {x : Point (dn n)} (h : Ccut j x ≠ 0) {l : Lvl n}
    (hl : j ≤ l) : chiCut (‖blk x l‖ / Real.sqrt n) ≠ 0 := by
  intro h0
  apply h
  unfold Ccut
  exact Finset.prod_eq_zero
    (by simp [hl] : l ∈ Finset.univ.filter (fun l' : Lvl n => j ≤ l')) h0

lemma blk_ne_zero_of_Ccut_ne {j : Lvl n} {x : Point (dn n)} (h : Ccut j x ≠ 0) {l : Lvl n}
    (hl : j ≤ l) : blk x l ≠ 0 := by
  intro h0
  apply factor_ne_zero_of_Ccut_ne h hl
  rw [h0, norm_zero, zero_div]
  exact chiCut_of_le (by norm_num)

lemma Ccut_ne_of_le {i j : Lvl n} (hji : j ≤ i) {x : Point (dn n)} (h : Ccut j x ≠ 0) :
    Ccut i x ≠ 0 := by
  unfold Ccut
  rw [Finset.prod_ne_zero_iff]
  intro l hl
  exact factor_ne_zero_of_Ccut_ne h (hji.trans (Finset.mem_filter.1 hl).2)

/-! ## Vanishing to second order -/

/-- If `Λ ∘ T` is of second order at `y`, then `Λ` annihilates `T y` and the derivatives of `T`
at `y`. -/
lemma quad_vanish {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (T : E → F) (Λ : F →L[ℝ] G) (y : E) (C : ℝ)
    (h : ∀ᶠ y' in nhds y, ‖Λ (T y')‖ ≤ C * ‖y' - y‖ ^ 2) :
    Λ (T y) = 0 ∧ ∀ v, Λ (fderiv ℝ T y v) = 0 := by
  have h0 : Λ (T y) = 0 := by
    have h1 := h.self_of_nhds
    simpa using h1
  refine ⟨h0, fun v => ?_⟩
  by_cases hd : DifferentiableAt ℝ T y
  · have h1 : HasFDerivAt (⇑Λ ∘ T) (Λ.comp (fderiv ℝ T y)) y :=
      Λ.hasFDerivAt.comp y hd.hasFDerivAt
    have h2 : HasFDerivAt (⇑Λ ∘ T) (0 : E →L[ℝ] G) y := by
      rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
      intro ε hε
      have hball : ∀ᶠ y' in nhds y, ‖y' - y‖ < ε / (|C| + 1) := by
        have hmem : Metric.ball y (ε / (|C| + 1)) ∈ nhds y :=
          Metric.ball_mem_nhds y (by positivity)
        filter_upwards [hmem] with y' hy'
        rwa [Metric.mem_ball, dist_eq_norm] at hy'
      filter_upwards [h, hball] with y' hy' hb
      show ‖Λ (T y') - Λ (T y) - 0‖ ≤ ε * ‖y' - y‖
      rw [h0, sub_zero, sub_zero]
      have e : (|C| + 1) * (ε / (|C| + 1)) = ε := by
        field_simp
      have h3 : |C| * ‖y' - y‖ ≤ ε := by
        calc |C| * ‖y' - y‖ ≤ (|C| + 1) * (ε / (|C| + 1)) :=
              mul_le_mul (by linarith) hb.le (norm_nonneg _) (by positivity)
          _ = ε := e
      calc ‖Λ (T y')‖ ≤ C * ‖y' - y‖ ^ 2 := hy'
        _ ≤ |C| * ‖y' - y‖ ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg _)
        _ = |C| * ‖y' - y‖ * ‖y' - y‖ := by ring
        _ ≤ ε * ‖y' - y‖ := mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
    have h3 := h1.unique h2
    have h4 := congrArg (fun L : E →L[ℝ] G => L v) h3
    simpa using h4
  · rw [fderiv_zero_of_not_differentiableAt hd]
    simp

/-- At a zero of the cutoff `C_j` the feature `Φ_{j,p}` and its derivatives vanish. -/
lemma feat_zero_of_Ccut (j : Lvl n) (p : Deg n) {y : Point (dn n)} (hy : Ccut j y = 0) :
    feat j p y = 0 ∧ ∀ v, fderiv ℝ (feat j p) y v = 0 := by
  have hq := quad_vanish (feat j p) (ContinuousLinearMap.id ℝ (Coef n)) y
    (Real.sqrt n * |aa n j p| * (Cg / n)) (Filter.Eventually.of_forall fun y' => ?_)
  · simpa using hq
  rw [ContinuousLinearMap.id_apply]
  have h1 := norm_feat_le j p y'
  by_cases hn : n = 0
  · subst hn
    simp only [CharP.cast_eq_zero, Real.sqrt_zero, zero_mul] at h1 ⊢
    exact h1
  have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  unfold Ccut at hy
  obtain ⟨l, hl, hl0⟩ := Finset.prod_eq_zero_iff.1 hy
  have hjl : j ≤ l := (Finset.mem_filter.1 hl).2
  have h2 : Ccut j y' ≤ Cg / n * ‖y' - y‖ ^ 2 := by
    have h3 := (Ccut_le_factor j y' hjl).trans (chiCut_le_sq_of_zero hl0)
    have h4 : (‖blk y' l‖ / Real.sqrt n - ‖blk y l‖ / Real.sqrt n) ^ 2 ≤ ‖y' - y‖ ^ 2 / n := by
      rw [← sub_div, div_pow, Real.sq_sqrt hnpos.le]
      refine div_le_div_of_nonneg_right ?_ hnpos.le
      have h5 : |‖blk y' l‖ - ‖blk y l‖| ≤ ‖y' - y‖ :=
        (abs_norm_sub_norm_le _ _).trans (norm_blk_sub_le y y' l)
      have h6 := pow_le_pow_left₀ (abs_nonneg _) h5 2
      rwa [sq_abs] at h6
    calc Ccut j y' ≤ Cg * (‖blk y' l‖ / Real.sqrt n - ‖blk y l‖ / Real.sqrt n) ^ 2 := h3
      _ ≤ Cg * (‖y' - y‖ ^ 2 / n) := mul_le_mul_of_nonneg_left h4 Cg_pos.le
      _ = Cg / n * ‖y' - y‖ ^ 2 := by ring
  rw [abs_of_nonneg (Ccut_nonneg j y')] at h1
  calc ‖feat j p y'‖ ≤ Real.sqrt n * |aa n j p| * Ccut j y' := h1
    _ ≤ Real.sqrt n * |aa n j p| * (Cg / n * ‖y' - y‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by ring

end SampQueryLB.Dev.Tensor

end

-- ==================== P2M.SampQueryLB.Tensor.Defect ====================

section

/-!
# Two disjoint groups of slots annihilate a feature and its derivatives

Zhou, Suzuki, arXiv:2611.05813, proof of Lemma A.2 (p. 91): a summand of the derivative of a
tensor power changes only one tensor factor, so one of the two sets of factors assigned to a point
is left unchanged. Here the same fact is obtained without a formula for the derivative: for a point `y` in the support of the cutoff and two disjoint groups of slots with
projections `R₁`, `R₂` onto the directions of `y`,

`‖(1 − R₁)(1 − R₂) Φ_{j,p}(y')‖² = c(y')² (1 − θ₁²)(1 − θ₂²) = O(‖y' − y‖⁴)`,

because `1 − θ_k = O(‖y' − y‖²)` (the directions `y_l / ‖y_l‖` are locally Lipschitz). By
`quad_vanish`, `(1 − R₁)(1 − R₂)` annihilates the feature at `y` and all its derivatives.
-/

open scoped RealInnerProductSpace

namespace SampQueryLB.Dev.Tensor

open SampQueryLB.WarmSLC OAI.LogConcaveSampling

/-- `|1 − Π t| ≤ Σ |1 − t|` for factors of absolute value at most `1`. -/
lemma abs_one_sub_prod_le (l : List ℝ) (h : ∀ t ∈ l, |t| ≤ 1) :
    |1 - l.prod| ≤ (l.map fun t => |1 - t|).sum ∧ |l.prod| ≤ 1 := by
  induction l with
  | nil => simp
  | cons t l ih =>
    obtain ⟨ih1, ih2⟩ := ih fun t' ht' => h t' (List.mem_cons_of_mem _ ht')
    have ht := h t List.mem_cons_self
    rw [List.prod_cons, List.map_cons, List.sum_cons]
    constructor
    · have e : 1 - t * l.prod = (1 - t) + t * (1 - l.prod) := by ring
      have h1 : |t * (1 - l.prod)| ≤ (l.map fun t => |1 - t|).sum := by
        rw [abs_mul]
        have h2 := mul_le_mul ht ih1 (abs_nonneg _) zero_le_one
        linarith
      rw [e]
      exact (abs_add_le _ _).trans (by linarith)
    · rw [abs_mul]
      calc |t| * |l.prod| ≤ 1 * 1 := mul_le_mul ht ih2 (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1

variable {n : ℕ}

lemma Ccut_le_one (j : Lvl n) (x : Point (dn n)) : Ccut j x ≤ 1 :=
  Finset.prod_le_one (fun _ _ => chiCut_nonneg _) (fun _ _ => chiCut_le_one _)

lemma vfield_isUnitVec (j : Lvl n) (p : Deg n) {y : Point (dn n)}
    (hy : ∀ l : Lvl n, j ≤ l → blk y l ≠ 0) (m : Fin (p.1 * S n j)) :
    IsUnitVec (vfield j p y m) := by
  have hl : lvl j p m < hh n + 1 := Nat.lt_succ_of_le (lvl_le j p m)
  exact uvec_isUnitVec y hl (hy ⟨lvl j p m, hl⟩ (le_lvl j p m))

/-- **The complements of two disjoint groups annihilate the feature and its derivatives.** -/
theorem feat_defect (j : Lvl n) (p : Deg n) {y : Point (dn n)} (hy : Ccut j y ≠ 0)
    {g₁ g₂ : List (Fin (p.1 * S n j))} (h₁ : g₁.Nodup) (h₂ : g₂.Nodup)
    (hd : ∀ m ∈ g₁, m ∉ g₂) :
    (1 - slotProd g₁ (vfield j p y))
        ((1 - slotProd g₂ (vfield j p y)) (blockProj j p (feat j p y))) = 0 ∧
      ∀ v, (1 - slotProd g₁ (vfield j p y))
        ((1 - slotProd g₂ (vfield j p y)) (blockProj j p (fderiv ℝ (feat j p) y v))) = 0 := by
  obtain ⟨Λ₀, hΛ₀⟩ : ∃ Λ₀ : Coef n →ₗ[ℝ] Ten (Fin (p.1 * S n j)) n,
      Λ₀ = ((1 - slotProd g₁ (vfield j p y)) * (1 - slotProd g₂ (vfield j p y))) ∘ₗ
        blockProj j p := ⟨_, rfl⟩
  have happ : ∀ Z, Λ₀ Z = (1 - slotProd g₁ (vfield j p y))
      ((1 - slotProd g₂ (vfield j p y)) (blockProj j p Z)) := by
    intro Z
    rw [hΛ₀]
    rfl
  have hyb : ∀ l : Lvl n, j ≤ l → blk y l ≠ 0 := fun l hl => blk_ne_zero_of_Ccut_ne hy hl
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = ∑ l : Lvl n, 2 / ‖blk y l‖ ^ 2 := ⟨_, rfl⟩
  have hDl : ∀ l : Lvl n, 2 / ‖blk y l‖ ^ 2 ≤ D := by
    intro l
    rw [hD]
    exact Finset.single_le_sum (f := fun l : Lvl n => 2 / ‖blk y l‖ ^ 2)
      (fun l _ => by positivity) (Finset.mem_univ l)
  have hD0 : 0 ≤ D := by
    rw [hD]
    exact Finset.sum_nonneg fun l _ => by positivity
  obtain ⟨Lg, hLg⟩ : ∃ Lg : ℝ, Lg = (g₁.length : ℝ) + g₂.length := ⟨_, rfl⟩
  have hLg1 : (g₁.length : ℝ) ≤ Lg := by
    rw [hLg]
    have : (0 : ℝ) ≤ g₂.length := Nat.cast_nonneg _
    linarith
  have hLg2 : (g₂.length : ℝ) ≤ Lg := by
    rw [hLg]
    have : (0 : ℝ) ≤ g₁.length := Nat.cast_nonneg _
    linarith
  have hev : ∀ᶠ y' in nhds y, ∀ l : Lvl n, j ≤ l → blk y' l ≠ 0 := by
    rw [Filter.eventually_all]
    intro l
    by_cases hl : j ≤ l
    · have hmem : Metric.ball y ‖blk y l‖ ∈ nhds y :=
        Metric.ball_mem_nhds y (norm_pos_iff.2 (hyb l hl))
      filter_upwards [hmem] with y' hy' _ h0
      rw [Metric.mem_ball, dist_eq_norm] at hy'
      have h1 := norm_blk_sub_le y y' l
      rw [h0, zero_sub, norm_neg] at h1
      linarith
    · exact Filter.Eventually.of_forall fun y' h => absurd h hl
  have hq := quad_vanish (feat j p) (LinearMap.toContinuousLinearMap Λ₀) y
    (Real.sqrt n * |aa n j p| * (2 * Lg * D)) ?_
  · constructor
    · have h := hq.1
      rw [LinearMap.coe_toContinuousLinearMap', happ] at h
      exact h
    · intro v
      have h := hq.2 v
      rw [LinearMap.coe_toContinuousLinearMap', happ] at h
      exact h
  filter_upwards [hev] with y' hy'b
  rw [LinearMap.coe_toContinuousLinearMap', happ, blockProj_feat_self, map_smul, map_smul,
    norm_smul, Real.norm_eq_abs]
  have hw := vfield_isUnitVec j p hyb
  have hv := vfield_isUnitVec j p hy'b
  have hsq := norm_sq_double_defect h₁ h₂ hd (fun m _ => hw m) (fun m _ => hw m) hv
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = ‖y' - y‖ := ⟨_, rfl⟩
  rw [← hδ]
  -- one factor of a group
  have hfac : ∀ m, |∑ c, vfield j p y m c * vfield j p y' m c| ≤ 1 ∧
      |1 - ∑ c, vfield j p y m c * vfield j p y' m c| ≤ D * δ ^ 2 := by
    intro m
    have hl : lvl j p m < hh n + 1 := Nat.lt_succ_of_le (lvl_le j p m)
    have hjl : j ≤ (⟨lvl j p m, hl⟩ : Lvl n) := le_lvl j p m
    have e : ∑ c, vfield j p y m c * vfield j p y' m c =
        ⟪dir y ⟨lvl j p m, hl⟩, dir y' ⟨lvl j p m, hl⟩⟫ := sum_uvec_mul y y' hl
    have hu := norm_dir (hyb _ hjl)
    have hu' := norm_dir (hy'b _ hjl)
    rw [e]
    constructor
    · have h := abs_real_inner_le_norm (dir y ⟨lvl j p m, hl⟩) (dir y' ⟨lvl j p m, hl⟩)
      rwa [hu, hu', one_mul] at h
    · rw [inner_eq_of_unit hu hu']
      have h1 := norm_dir_sub_le (hyb _ hjl) (hy'b _ hjl)
      have hbn : 0 < ‖blk y ⟨lvl j p m, hl⟩‖ := norm_pos_iff.2 (hyb _ hjl)
      have h2 : ‖dir y' ⟨lvl j p m, hl⟩ - dir y ⟨lvl j p m, hl⟩‖ ^ 2 ≤
          (2 * ‖y' - y‖ / ‖blk y ⟨lvl j p m, hl⟩‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
      have h3 : (2 * ‖y' - y‖ / ‖blk y ⟨lvl j p m, hl⟩‖) ^ 2 / 2 =
          2 / ‖blk y ⟨lvl j p m, hl⟩‖ ^ 2 * δ ^ 2 := by
        rw [hδ]
        ring
      have h4 := mul_le_mul_of_nonneg_right (hDl ⟨lvl j p m, hl⟩) (sq_nonneg δ)
      have e2 : 1 - (1 - ‖dir y' ⟨lvl j p m, hl⟩ - dir y ⟨lvl j p m, hl⟩‖ ^ 2 / 2) =
          ‖dir y' ⟨lvl j p m, hl⟩ - dir y ⟨lvl j p m, hl⟩‖ ^ 2 / 2 := by ring
      rw [e2, abs_of_nonneg (by positivity)]
      linarith
  -- one group
  have hθ : ∀ g : List (Fin (p.1 * S n j)), (g.length : ℝ) ≤ Lg →
      0 ≤ 1 - (g.map fun m => ∑ c, vfield j p y m c * vfield j p y' m c).prod ^ 2 ∧
        1 - (g.map fun m => ∑ c, vfield j p y m c * vfield j p y' m c).prod ^ 2 ≤
          2 * Lg * D * δ ^ 2 := by
    intro g hg
    have hprod := abs_one_sub_prod_le
      (g.map fun m => ∑ c, vfield j p y m c * vfield j p y' m c) (by
        intro t ht
        obtain ⟨m, _, rfl⟩ := List.mem_map.1 ht
        exact (hfac m).1)
    have hsum : ((g.map fun m => ∑ c, vfield j p y m c * vfield j p y' m c).map
        fun t => |1 - t|).sum ≤ g.length * (D * δ ^ 2) := by
      have h7 := List.sum_le_card_nsmul
        ((g.map fun m => ∑ c, vfield j p y m c * vfield j p y' m c).map fun t => |1 - t|)
        (D * δ ^ 2) (by
          intro x hx
          obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
          obtain ⟨m, _, rfl⟩ := List.mem_map.1 ht
          exact (hfac m).2)
      rw [List.length_map, List.length_map, nsmul_eq_mul] at h7
      exact h7
    obtain ⟨θ, hθd⟩ : ∃ θ : ℝ,
        θ = (g.map fun m => ∑ c, vfield j p y m c * vfield j p y' m c).prod := ⟨_, rfl⟩
    rw [← hθd] at hprod ⊢
    have hθ1 := abs_le.1 hprod.2
    have hθ2 := (abs_le.1 (hprod.1.trans hsum)).2
    have hDδ : 0 ≤ D * δ ^ 2 := mul_nonneg hD0 (sq_nonneg δ)
    have hθ4 : 1 - θ ≤ Lg * (D * δ ^ 2) := hθ2.trans (mul_le_mul_of_nonneg_right hg hDδ)
    have hθ3 : 0 ≤ 1 - θ := by linarith [hθ1.2]
    have hθ5 : 0 ≤ 1 + θ := by linarith [hθ1.1]
    constructor
    · nlinarith [mul_nonneg hθ3 hθ5]
    · nlinarith [mul_le_mul_of_nonneg_left (by linarith [hθ1.2] : 1 + θ ≤ 2) hθ3]
  obtain ⟨P₁, hP₁⟩ : ∃ P₁ : ℝ,
      P₁ = 1 - (g₁.map fun m => ∑ c, vfield j p y m c * vfield j p y' m c).prod ^ 2 := ⟨_, rfl⟩
  obtain ⟨P₂, hP₂⟩ : ∃ P₂ : ℝ,
      P₂ = 1 - (g₂.map fun m => ∑ c, vfield j p y m c * vfield j p y' m c).prod ^ 2 := ⟨_, rfl⟩
  have hb₁ := hθ g₁ hLg1
  have hb₂ := hθ g₂ hLg2
  rw [← hP₁] at hb₁
  rw [← hP₂] at hb₂
  rw [← hP₁, ← hP₂] at hsq
  have hB0 : 0 ≤ 2 * Lg * D * δ ^ 2 := hb₁.1.trans hb₁.2
  have hW : ‖(1 - slotProd g₁ (vfield j p y))
      ((1 - slotProd g₂ (vfield j p y)) (pureT (vfield j p y')))‖ ≤ 2 * Lg * D * δ ^ 2 := by
    refine le_of_sq_le_sq ?_ hB0
    rw [hsq, sq]
    exact mul_le_mul hb₁.2 hb₂.2 hb₂.1 hB0
  have hc : |Real.sqrt n * aa n j p * Ccut j y'| ≤ Real.sqrt n * |aa n j p| := by
    rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Ccut_nonneg j y')]
    exact mul_le_of_le_one_right (by positivity) (Ccut_le_one j y')
  calc |Real.sqrt n * aa n j p * Ccut j y'| *
        ‖(1 - slotProd g₁ (vfield j p y))
          ((1 - slotProd g₂ (vfield j p y)) (pureT (vfield j p y')))‖
      ≤ Real.sqrt n * |aa n j p| * (2 * Lg * D * δ ^ 2) :=
        mul_le_mul hc hW (norm_nonneg _) (by positivity)
    _ = Real.sqrt n * |aa n j p| * (2 * Lg * D) * δ ^ 2 := by ring

end SampQueryLB.Dev.Tensor

end

-- ==================== P2M.SampQueryLB.Lemma58 ====================

section

/-!
# Lemma 5.8: locality of the measurements of earlier fields

Zhou, Suzuki, arXiv:2611.05813, Lemma 5.8 (p. 43), with Lemma 5.7 = Lemma A.2 and Lemma A.1
(Appendix A, pp. 90–92). For `j < i` the feature `Φ_{j,p}` is, in its block, a multiple of a pure
tensor in which the directions of the levels `≥ i` appear as `ψ_i^{⊗N}`, `N = p K^{i−j} ≥ 4K`.
With `k' = ⌊K/(st)⌋`, the slots of these levels contain `4st` disjoint chunks, each a copy of the
slots of `ψ_i^{⊗k'}` (`chunkSlot`). The chunks are assigned to the pairs of a point of `B`, a
point of `A` and two signs, and `slot_angle` gives, block by block,

`|⟨X, Y⟩| ≤ 2 √(st) |⟨ψ_i(x), ψ_i(y)⟩|^{k'} ‖X‖ ‖Y‖ ≤ 2 √(st) e^{−K r²/(4st)} ‖X‖ ‖Y‖`.
-/

open scoped RealInnerProductSpace

namespace SampQueryLB.Dev.Tensor

open SampQueryLB.WarmSLC OAI.LogConcaveSampling

variable {n : ℕ}

/-! ## The inner product of two tensors `ψ_i` -/

lemma psi_eq_pureT (i : Lvl n) (x : Point (dn n)) :
    psi i x = pureT (fun m : Fin (S n i) => uvec x ((i : ℕ) + slotLevel (KK n) (m : ℕ))) := rfl

/-- A product over the slots of `ψ_i` of a function of the level. -/
lemma prod_slotLevel (i : Lvl n) (F : ℕ → ℝ) :
    ∏ m : Fin (S n i), F (slotLevel (KK n) (m : ℕ)) =
      ∏ l' : Fin (hh n - i + 1), F l' ^ (KK n ^ (l' : ℕ)) := by
  have hS : ∑ l' : Fin (hh n - i + 1), KK n ^ (l' : ℕ) = S n i :=
    Fin.sum_univ_eq_sum_range (fun k => KK n ^ k) _
  let e : (Σ l' : Fin (hh n - i + 1), Fin (KK n ^ (l' : ℕ))) ≃ Fin (S n i) :=
    finSigmaFinEquiv.trans (finCongr hS)
  have he : ∀ z, ((e z : Fin (S n i)) : ℕ) = sig (KK n) z.1 + z.2 := by
    intro z
    show ((finSigmaFinEquiv z : Fin (∑ l' : Fin (hh n - i + 1), KK n ^ (l' : ℕ))) : ℕ) = _
    rw [finSigmaFinEquiv_apply]
    congr 1
    simp only [Fin.val_castLE]
    exact Fin.sum_univ_eq_sum_range (fun k => KK n ^ k) _
  rw [← Equiv.prod_comp e, Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun l' _ => ?_
  have h : ∀ c : Fin (KK n ^ (l' : ℕ)),
      F (slotLevel (KK n) ((e ⟨l', c⟩ : Fin (S n i)) : ℕ)) = F l' := by
    intro c
    rw [he, slotLevel_sig_add (one_le_KK n) _ _ c.2]
  simp_rw [h]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

lemma inner_psi (i : Lvl n) (x y : Point (dn n)) :
    ⟪psi i x, psi i y⟫ = ∏ l' : Fin (hh n - i + 1),
      (∑ c, uvec x ((i : ℕ) + l') c * uvec y ((i : ℕ) + l') c) ^ (KK n ^ (l' : ℕ)) := by
  rw [psi_eq_pureT, psi_eq_pureT, inner_pureT]
  exact prod_slotLevel i fun l => ∑ c, uvec x ((i : ℕ) + l) c * uvec y ((i : ℕ) + l) c

lemma norm_psi {i : Lvl n} {x : Point (dn n)} (hx : Ccut i x ≠ 0) : ‖psi i x‖ = 1 := by
  rw [psi_eq_pureT]
  refine norm_pureT fun m => ?_
  have h1 : slotLevel (KK n) (m : ℕ) ≤ hh n - i :=
    slotLevel_le _ _ (by rw [← S_eq_sig]; exact m.2)
  have h2 : (i : ℕ) ≤ hh n := Nat.lt_succ_iff.1 i.2
  have hl : (i : ℕ) + slotLevel (KK n) (m : ℕ) < hh n + 1 := by omega
  exact uvec_isUnitVec x hl
    (blk_ne_zero_of_Ccut_ne hx (l := ⟨(i : ℕ) + slotLevel (KK n) (m : ℕ), hl⟩)
      (Nat.le_add_right _ _))

/-- The separation hypothesis bounds the inner product of the two tensors. -/
lemma abs_inner_psi_le {i : Lvl n} {x y : Point (dn n)} (hx : Ccut i x ≠ 0) (hy : Ccut i y ≠ 0)
    {r : ℝ} (hr : 0 < r) (h1 : r ≤ ‖psi i x - psi i y‖) (h2 : r ≤ ‖psi i x + psi i y‖) :
    |⟪psi i x, psi i y⟫| ≤ 1 - r ^ 2 / 2 := by
  have hnx := norm_psi hx
  have hny := norm_psi hy
  have e1 := norm_sub_sq_real (psi i x) (psi i y)
  have e2 := norm_add_sq_real (psi i x) (psi i y)
  rw [hnx, hny] at e1 e2
  have h3 : r ^ 2 ≤ ‖psi i x - psi i y‖ ^ 2 := pow_le_pow_left₀ hr.le h1 2
  have h4 : r ^ 2 ≤ ‖psi i x + psi i y‖ ^ 2 := pow_le_pow_left₀ hr.le h2 2
  rw [abs_le]
  constructor <;> linarith

/-! ## The decay along one chunk -/

section Chunk

variable {i j : Lvl n} (hji : j < i) (p : Deg n) {ts k' : ℕ} (hk : ts * k' ≤ KK n)

/-- The list of slots of the chunk `(e, q)`. -/
noncomputable def chunkList (e : Fin (2 * 2)) (q : Fin ts) : List (Fin (p.1 * S n j)) :=
  (Finset.univ : Finset (ChunkIdx n i k')).toList.map (chunkSlot hji p hk e q)

lemma nodup_chunkList (e : Fin (2 * 2)) (q : Fin ts) : (chunkList hji p hk e q).Nodup :=
  (Finset.nodup_toList _).map fun _ _ h => (chunkSlot_injective hji p hk h).2.2

lemma mem_chunkList {e : Fin (2 * 2)} {q : Fin ts} {m : Fin (p.1 * S n j)}
    (hm : m ∈ chunkList hji p hk e q) : ∃ z, chunkSlot hji p hk e q z = m := by
  obtain ⟨z, _, hz⟩ := List.mem_map.1 hm
  exact ⟨z, hz⟩

lemma chunkList_disjoint {e e' : Fin (2 * 2)} {q q' : Fin ts} (hne : (e, q) ≠ (e', q'))
    {m : Fin (p.1 * S n j)} (hm : m ∈ chunkList hji p hk e q) :
    m ∉ chunkList hji p hk e' q' := by
  intro hm'
  obtain ⟨z, hz⟩ := mem_chunkList hji p hk hm
  obtain ⟨z', hz'⟩ := mem_chunkList hji p hk hm'
  have h := chunkSlot_injective hji p hk (hz.trans hz'.symm)
  exact hne (Prod.ext h.1 h.2.1)

/-- Along a chunk the product of the inner products of the directions is the `k'`-th power of
the inner product of the two tensors `ψ_i`. -/
lemma prod_chunkList (e : Fin (2 * 2)) (q : Fin ts) (x y : Point (dn n)) :
    ((chunkList hji p hk e q).map
        fun m => |∑ c, vfield j p x m c * vfield j p y m c|).prod =
      |⟪psi i x, psi i y⟫| ^ k' := by
  unfold chunkList
  rw [List.map_map, Finset.prod_map_toList]
  have h : ∀ z : ChunkIdx n i k',
      ((fun m => |∑ c, vfield j p x m c * vfield j p y m c|) ∘ chunkSlot hji p hk e q) z =
        |∑ c, uvec x ((i : ℕ) + z.1) c * uvec y ((i : ℕ) + z.1) c| := by
    intro z
    show |∑ c, uvec x (lvl j p (chunkSlot hji p hk e q z)) c *
      uvec y (lvl j p (chunkSlot hji p hk e q z)) c| = _
    rw [lvl_chunkSlot]
  rw [Finset.prod_congr rfl fun z _ => h z, Fintype.prod_sigma, inner_psi, Finset.abs_prod,
    ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun l' _ => ?_
  dsimp only
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, abs_pow, ← pow_mul, mul_comm]

end Chunk

/-! ## The generators of the observation span in one block -/

/-- In block `(j, p)` a generator of `obsSpan i A` vanishes, unless `j < i` and it is the feature
`Φ_{j,p}` or one of its derivatives at a point of `A` in the support of the cutoff `C_j`. -/
lemma blockProj_gen (i j : Lvl n) (p : Deg n) (A : Set (Point (dn n))) {a : Coef n}
    (ha : ∃ (j' : Lvl n) (p' : Deg n) (x : Point (dn n)), j' < i ∧ x ∈ A ∧
      (a = feat j' p' x ∨ ∃ v : Point (dn n), a = fderiv ℝ (feat j' p') x v)) :
    blockProj j p a = 0 ∨ ∃ x ∈ A, Ccut j x ≠ 0 ∧ j < i ∧
      (a = feat j p x ∨ ∃ v : Point (dn n), a = fderiv ℝ (feat j p) x v) := by
  obtain ⟨j', p', x, hj', hxA, hcase⟩ := ha
  by_cases hb : (j, p) = (j', p')
  · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hb
    by_cases hC : Ccut j x = 0
    · left
      obtain ⟨h0, h1⟩ := feat_zero_of_Ccut j p hC
      rcases hcase with rfl | ⟨v, rfl⟩
      · rw [h0, map_zero]
      · rw [h1 v, map_zero]
    · exact Or.inr ⟨x, hxA, hC, hj', hcase⟩
  · left
    rcases hcase with rfl | ⟨v, rfl⟩
    · exact blockProj_feat_ne hb x
    · have hq := quad_vanish (feat j' p') (LinearMap.toContinuousLinearMap (blockProj j p)) x 0
        (Filter.Eventually.of_forall fun y' => by
          rw [LinearMap.coe_toContinuousLinearMap', blockProj_feat_ne hb y', norm_zero, zero_mul])
      have h := hq.2 v
      rwa [LinearMap.coe_toContinuousLinearMap'] at h

/-! ## The estimate in one block -/

/-- The exponent: `k' = ⌊K/(ts)⌋ ≥ K/(2ts)`. -/
lemma pow_le_exp_of_div {K s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) (hst : 2 * s * t ≤ K) {r a : ℝ}
    (ha0 : 0 ≤ a) (ha : a ≤ 1 - r ^ 2 / 2) :
    a ^ (K / (t * s)) ≤ Real.exp (-((K : ℝ) * r ^ 2 / (4 * s * t))) := by
  have hts : 0 < t * s := Nat.mul_pos ht hs
  have h1 : K < t * s * (K / (t * s)) + t * s := by
    have := Nat.lt_mul_div_succ K hts
    rwa [mul_add, mul_one] at this
  have h2 : 2 * (t * s) ≤ K := by
    have : 2 * (t * s) = 2 * s * t := by ring
    omega
  have h3 : K ≤ 2 * (t * s * (K / (t * s))) := by omega
  have h4 : (K : ℝ) ≤ 2 * ((t : ℝ) * s * ((K / (t * s) : ℕ) : ℝ)) := by exact_mod_cast h3
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have htR : (0 : ℝ) < t := by exact_mod_cast ht
  calc a ^ (K / (t * s)) ≤ (1 - r ^ 2 / 2) ^ (K / (t * s)) := pow_le_pow_left₀ ha0 ha _
    _ ≤ Real.exp (-(r ^ 2 / 2)) ^ (K / (t * s)) := by
        refine pow_le_pow_left₀ (ha0.trans ha) ?_ _
        have := Real.add_one_le_exp (-(r ^ 2 / 2))
        linarith
    _ = Real.exp (((K / (t * s) : ℕ) : ℝ) * -(r ^ 2 / 2)) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp (-((K : ℝ) * r ^ 2 / (4 * s * t))) := by
        refine Real.exp_le_exp.2 ?_
        have h5 : (K : ℝ) * r ^ 2 / (4 * s * t) ≤ ((K / (t * s) : ℕ) : ℝ) * (r ^ 2 / 2) := by
          rw [div_le_iff₀ (by positivity)]
          nlinarith [mul_le_mul_of_nonneg_right h4 (sq_nonneg r)]
        linarith

/-- **Lemma 5.8, as a bound for inner products.** -/
theorem obsSpan_inner_le (i : Lvl n) {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t)
    (hst : 2 * s * t ≤ KK n) {r : ℝ} (hr : 0 < r) (A B : Finset (Point (dn n)))
    (hA : A.card ≤ s) (hB : B.card ≤ t)
    (hsep : ∀ x ∈ A, ∀ y ∈ B, 0 < Ccut i x * Ccut i y →
      r ≤ ‖psi i x - psi i y‖ ∧ r ≤ ‖psi i x + psi i y‖)
    {X Y : Coef n} (hX : X ∈ obsSpan i (A : Set (Point (dn n))))
    (hY : Y ∈ obsSpan i (B : Set (Point (dn n)))) :
    |⟪X, Y⟫| ≤ 2 * Real.sqrt ((s : ℝ) * t) *
      Real.exp (-((KK n : ℝ) * r ^ 2 / (4 * s * t))) * ‖X‖ * ‖Y‖ := by
  classical
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = Real.exp (-((KK n : ℝ) * r ^ 2 / (4 * s * t))) := ⟨_, rfl⟩
  rw [← hη]
  have hη0 : 0 ≤ η := by rw [hη]; exact (Real.exp_pos _).le
  -- the points in the support of the cutoff
  obtain ⟨A', hA'⟩ : ∃ A' : Finset (Point (dn n)), A' = A.filter fun x => Ccut i x ≠ 0 := ⟨_, rfl⟩
  obtain ⟨B', hB'⟩ : ∃ B' : Finset (Point (dn n)), B' = B.filter fun y => Ccut i y ≠ 0 := ⟨_, rfl⟩
  have hA'iff : ∀ x : Point (dn n), x ∈ A' ↔ x ∈ A ∧ Ccut i x ≠ 0 := fun x => by
    rw [hA', Finset.mem_filter]
  have hB'iff : ∀ y : Point (dn n), y ∈ B' ↔ y ∈ B ∧ Ccut i y ≠ 0 := fun y => by
    rw [hB', Finset.mem_filter]
  have hA'mem : ∀ x : {x // x ∈ A'}, x.1 ∈ A ∧ Ccut i x.1 ≠ 0 := fun x => (hA'iff x.1).1 x.2
  have hB'mem : ∀ y : {y // y ∈ B'}, y.1 ∈ B ∧ Ccut i y.1 ≠ 0 := fun y => (hB'iff y.1).1 y.2
  have hcA : Fintype.card {x // x ∈ A'} ≤ s := by
    rw [Fintype.card_coe, hA']
    exact (Finset.card_filter_le _ _).trans hA
  have hcB : Fintype.card {y // y ∈ B'} ≤ t := by
    rw [Fintype.card_coe, hB']
    exact (Finset.card_filter_le _ _).trans hB
  obtain ⟨ιA⟩ : Nonempty (Function.Embedding {x // x ∈ A'} (Fin s)) :=
    Function.Embedding.nonempty_of_card_le (by rwa [Fintype.card_fin])
  obtain ⟨ιB⟩ : Nonempty (Function.Embedding {y // y ∈ B'} (Fin t)) :=
    Function.Embedding.nonempty_of_card_le (by rwa [Fintype.card_fin])
  have hk : t * s * (KK n / (t * s)) ≤ KK n := Nat.mul_div_le _ _
  -- the estimate in each block
  have hblock : ∀ b : Lvl n × Deg n, |⟪blockProj b.1 b.2 X, blockProj b.1 b.2 Y⟫| ≤
      2 * Real.sqrt ((s : ℝ) * t) * η * (‖blockProj b.1 b.2 X‖ * ‖blockProj b.1 b.2 Y‖) := by
    rintro ⟨j, p⟩
    show |⟪blockProj j p X, blockProj j p Y⟫| ≤
      2 * Real.sqrt ((s : ℝ) * t) * η * (‖blockProj j p X‖ * ‖blockProj j p Y‖)
    by_cases hji : j < i
    · -- the chunks
      obtain ⟨ch, hch⟩ : ∃ ch : {y // y ∈ B'} × Fin 2 → {x // x ∈ A'} × Fin 2 →
          List (Fin (p.1 * S n j)), ch = fun g h => chunkList hji p hk
            (finProdFinEquiv (g.2, h.2)) (finProdFinEquiv (ιB g.1, ιA h.1)) := ⟨_, rfl⟩
      have hnd : ∀ g h, (ch g h).Nodup := fun g h => by
        rw [hch]
        exact nodup_chunkList hji p hk _ _
      have hdisj : ∀ g h g' h', (g, h) ≠ (g', h') → ∀ m ∈ ch g h, m ∉ ch g' h' := by
        intro g h g' h' hne m hm
        rw [hch] at hm ⊢
        refine chunkList_disjoint hji p hk (fun e => hne ?_) hm
        have e1 := finProdFinEquiv.injective (Prod.ext_iff.1 e).1
        have e2 := finProdFinEquiv.injective (Prod.ext_iff.1 e).2
        have e3 := ιB.injective (Prod.ext_iff.1 e2).1
        have e4 := ιA.injective (Prod.ext_iff.1 e2).2
        exact Prod.ext (Prod.ext e3 (Prod.ext_iff.1 e1).1) (Prod.ext e4 (Prod.ext_iff.1 e1).2)
      have hunit : ∀ (w : Point (dn n)), Ccut i w ≠ 0 → ∀ g h, ∀ m ∈ ch g h,
          IsUnitVec (vfield j p w m) := by
        intro w hw g h m hm
        rw [hch] at hm
        obtain ⟨z, rfl⟩ := mem_chunkList hji p hk hm
        have hl : lvl j p (chunkSlot hji p hk (finProdFinEquiv (g.2, h.2))
            (finProdFinEquiv (ιB g.1, ιA h.1)) z) < hh n + 1 :=
          Nat.lt_succ_of_le (lvl_le j p _)
        refine uvec_isUnitVec w hl (blk_ne_zero_of_Ccut_ne hw ?_)
        show (i : ℕ) ≤ lvl j p _
        rw [lvl_chunkSlot]
        exact Nat.le_add_right _ _
      have hdecay : ∀ g h, ((ch g h).map fun m =>
          |∑ c, vfield j p h.1.1 m c * vfield j p g.1.1 m c|).prod ≤ η := by
        intro g h
        rw [hch, prod_chunkList, hη]
        have hx := hA'mem h.1
        have hy := hB'mem g.1
        have hpos : 0 < Ccut i h.1.1 * Ccut i g.1.1 :=
          mul_pos (lt_of_le_of_ne (Ccut_nonneg i _) (Ne.symm hx.2))
            (lt_of_le_of_ne (Ccut_nonneg i _) (Ne.symm hy.2))
        obtain ⟨h1, h2⟩ := hsep _ hx.1 _ hy.1 hpos
        exact pow_le_exp_of_div hs ht hst (abs_nonneg _) (abs_inner_psi_le hx.2 hy.2 hr h1 h2)
      have hgd : ∀ (y : {y // y ∈ B'}), ∀ m ∈ grp ch (y, 0), m ∉ grp ch (y, 1) := by
        intro y m hm hm'
        obtain ⟨h, hh'⟩ := (mem_grp ch (y, 0) m).1 hm
        obtain ⟨h', hh''⟩ := (mem_grp ch (y, 1) m).1 hm'
        exact hdisj (y, 0) h (y, 1) h' (by simp) m hh' hh''
      -- `Y` in the block
      have hYb : blockProj j p Y ∈ Submodule.span ℝ {Z : Ten (Fin (p.1 * S n j)) n |
          ∃ y : {y // y ∈ B'}, (1 - slotProd (grp ch (y, 0)) (vfield j p y.1))
            ((1 - slotProd (grp ch (y, 1)) (vfield j p y.1)) Z) = 0} := by
        have hle : obsSpan i (B : Set (Point (dn n))) ≤ (Submodule.span ℝ
            {Z : Ten (Fin (p.1 * S n j)) n | ∃ y : {y // y ∈ B'},
              (1 - slotProd (grp ch (y, 0)) (vfield j p y.1))
                ((1 - slotProd (grp ch (y, 1)) (vfield j p y.1)) Z) = 0}).comap
            (blockProj j p) := by
          unfold obsSpan
          rw [Submodule.span_le]
          intro a ha
          rw [SetLike.mem_coe, Submodule.mem_comap]
          rcases blockProj_gen i j p (B : Set (Point (dn n))) ha with h0 | ⟨y, hyB, hC, _, hc⟩
          · rw [h0]
            exact Submodule.zero_mem _
          · have hyB' : y ∈ B' := (hB'iff y).2 ⟨hyB, Ccut_ne_of_le hji.le hC⟩
            have hfd := feat_defect j p hC (nodup_grp hnd hdisj (⟨y, hyB'⟩, 0))
              (nodup_grp hnd hdisj (⟨y, hyB'⟩, 1)) (hgd ⟨y, hyB'⟩)
            refine Submodule.subset_span ⟨⟨y, hyB'⟩, ?_⟩
            rcases hc with rfl | ⟨v, rfl⟩
            · exact hfd.1
            · exact hfd.2 v
        exact hle hY
      -- `X` in the block
      have hXb : blockProj j p X ∈ Submodule.span ℝ {Z : Ten (Fin (p.1 * S n j)) n |
          ∃ x : {x // x ∈ A'}, ∀ g : {y // y ∈ B'} × Fin 2,
            (1 - slotProd (ch g (x, 0)) (vfield j p x.1))
              ((1 - slotProd (ch g (x, 1)) (vfield j p x.1)) Z) = 0} := by
        have hle : obsSpan i (A : Set (Point (dn n))) ≤ (Submodule.span ℝ
            {Z : Ten (Fin (p.1 * S n j)) n | ∃ x : {x // x ∈ A'},
              ∀ g : {y // y ∈ B'} × Fin 2, (1 - slotProd (ch g (x, 0)) (vfield j p x.1))
                ((1 - slotProd (ch g (x, 1)) (vfield j p x.1)) Z) = 0}).comap
            (blockProj j p) := by
          unfold obsSpan
          rw [Submodule.span_le]
          intro a ha
          rw [SetLike.mem_coe, Submodule.mem_comap]
          rcases blockProj_gen i j p (A : Set (Point (dn n))) ha with h0 | ⟨x, hxA, hC, _, hc⟩
          · rw [h0]
            exact Submodule.zero_mem _
          · have hxA' : x ∈ A' := (hA'iff x).2 ⟨hxA, Ccut_ne_of_le hji.le hC⟩
            refine Submodule.subset_span ⟨⟨x, hxA'⟩, fun g => ?_⟩
            have hfd := feat_defect j p hC (hnd g (⟨x, hxA'⟩, 0)) (hnd g (⟨x, hxA'⟩, 1))
              (hdisj g (⟨x, hxA'⟩, 0) g (⟨x, hxA'⟩, 1) (by simp))
            rcases hc with rfl | ⟨v, rfl⟩
            · exact hfd.1
            · exact hfd.2 v
        exact hle hX
      have hang := slot_angle (fun x : {x // x ∈ A'} => vfield j p x.1)
        (fun y : {y // y ∈ B'} => vfield j p y.1) ch hnd hdisj
        (fun g h m hm => hunit h.1.1 (hA'mem h.1).2 g h m hm)
        (fun g h m hm => hunit g.1.1 (hB'mem g.1).2 g h m hm) hdecay
        (blockProj j p X) (blockProj j p Y) hYb hXb
      -- from the squares to the absolute value
      obtain ⟨u, hu⟩ : ∃ u : ℝ, u = ‖blockProj j p X‖ * ‖blockProj j p Y‖ := ⟨_, rfl⟩
      have hu0 : 0 ≤ u := by rw [hu]; positivity
      rw [← hu]
      have hcard : ((2 * Fintype.card {y // y ∈ B'} : ℕ) : ℝ) *
          ((2 * Fintype.card {x // x ∈ A'} : ℕ) : ℝ) ≤ 4 * ((s : ℝ) * t) := by
        have h1 : ((Fintype.card {y // y ∈ B'} : ℕ) : ℝ) ≤ t := by exact_mod_cast hcB
        have h2 : ((Fintype.card {x // x ∈ A'} : ℕ) : ℝ) ≤ s := by exact_mod_cast hcA
        have h3 : (0 : ℝ) ≤ (Fintype.card {x // x ∈ A'} : ℕ) := Nat.cast_nonneg _
        have h4 : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg _
        push_cast
        nlinarith [mul_le_mul h1 h2 h3 h4]
      have hsq : ⟪blockProj j p X, blockProj j p Y⟫ ^ 2 ≤
          (2 * Real.sqrt ((s : ℝ) * t) * η * u) ^ 2 := by
        have e : (2 * Real.sqrt ((s : ℝ) * t) * η * u) ^ 2 = 4 * ((s : ℝ) * t) * η ^ 2 * u ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
          ring
        rw [e]
        calc ⟪blockProj j p X, blockProj j p Y⟫ ^ 2
            ≤ ((2 * Fintype.card {y // y ∈ B'} : ℕ) : ℝ) *
                ((2 * Fintype.card {x // x ∈ A'} : ℕ) : ℝ) * η ^ 2 *
                ‖blockProj j p X‖ ^ 2 * ‖blockProj j p Y‖ ^ 2 := hang
          _ = ((2 * Fintype.card {y // y ∈ B'} : ℕ) : ℝ) *
                ((2 * Fintype.card {x // x ∈ A'} : ℕ) : ℝ) * (η ^ 2 * u ^ 2) := by
              rw [hu]; ring
          _ ≤ 4 * ((s : ℝ) * t) * (η ^ 2 * u ^ 2) :=
              mul_le_mul_of_nonneg_right hcard (by positivity)
          _ = _ := by ring
      exact abs_le_of_sq_le_sq hsq (by positivity)
    · -- no generator lives in a block with `j ≥ i`
      have hle : obsSpan i (A : Set (Point (dn n))) ≤ LinearMap.ker (blockProj j p) := by
        unfold obsSpan
        rw [Submodule.span_le]
        intro a ha
        rcases blockProj_gen i j p (A : Set (Point (dn n))) ha with h0 | ⟨_, _, _, hlt, _⟩
        · exact h0
        · exact absurd hlt hji
      have h0 : blockProj j p X = 0 := hle hX
      rw [h0, inner_zero_left, abs_zero, norm_zero, zero_mul, mul_zero]
  -- sum over the blocks
  have hsum : ∑ b : Lvl n × Deg n, ‖blockProj b.1 b.2 X‖ * ‖blockProj b.1 b.2 Y‖ ≤ ‖X‖ * ‖Y‖ := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Lvl n × Deg n))
      (fun b => ‖blockProj b.1 b.2 X‖) (fun b => ‖blockProj b.1 b.2 Y‖)
    rw [← norm_sq_eq_sum_blocks, ← norm_sq_eq_sum_blocks, ← mul_pow] at h1
    exact le_of_sq_le_sq h1 (by positivity)
  rw [inner_eq_sum_blocks]
  calc |∑ b : Lvl n × Deg n, ⟪blockProj b.1 b.2 X, blockProj b.1 b.2 Y⟫|
      ≤ ∑ b : Lvl n × Deg n, |⟪blockProj b.1 b.2 X, blockProj b.1 b.2 Y⟫| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ b : Lvl n × Deg n, 2 * Real.sqrt ((s : ℝ) * t) * η *
          (‖blockProj b.1 b.2 X‖ * ‖blockProj b.1 b.2 Y‖) :=
        Finset.sum_le_sum fun b _ => hblock b
    _ = 2 * Real.sqrt ((s : ℝ) * t) * η *
          ∑ b : Lvl n × Deg n, ‖blockProj b.1 b.2 X‖ * ‖blockProj b.1 b.2 Y‖ :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ 2 * Real.sqrt ((s : ℝ) * t) * η * (‖X‖ * ‖Y‖) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by ring

end SampQueryLB.Dev.Tensor

namespace SampQueryLB.Dev

open SampQueryLB.WarmSLC OAI.LogConcaveSampling SampQueryLB.Dev.Tensor

/-- **Lemma 5.8 (locality of the measurements of earlier fields).** -/
theorem lemma_5_8_main :
    ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n → ∀ (i : Lvl n) (s t : ℕ), 1 ≤ s → 1 ≤ t → 2 * s * t ≤ KK n →
      ∀ r : ℝ, 0 < r → ∀ A B : Finset (Point (dn n)), A.card ≤ s → B.card ≤ t →
        (∀ x ∈ A, ∀ y ∈ B, 0 < Ccut i x * Ccut i y →
          r ≤ ‖psi i x - psi i y‖ ∧ r ≤ ‖psi i x + psi i y‖) →
        ‖(obsSpan i (A : Set (Point (dn n)))).starProjection ∘L
            (obsSpan i (B : Set (Point (dn n)))).starProjection‖ ≤
          2 * Real.sqrt ((s : ℝ) * t) * Real.exp (-((KK n : ℝ) * r ^ 2 / (4 * s * t))) := by
  refine ⟨0, fun n _ i s t hs ht hst r hr A B hA hB hsep => ?_⟩
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = 2 * Real.sqrt ((s : ℝ) * t) *
      Real.exp (-((KK n : ℝ) * r ^ 2 / (4 * s * t))) := ⟨_, rfl⟩
  rw [← hε]
  have hε0 : 0 ≤ ε := by rw [hε]; positivity
  refine ContinuousLinearMap.opNorm_le_bound _ hε0 fun w => ?_
  rw [ContinuousLinearMap.comp_apply]
  obtain ⟨Y, hYd⟩ : ∃ Y : Coef n, Y = (obsSpan i (B : Set (Point (dn n)))).starProjection w :=
    ⟨_, rfl⟩
  obtain ⟨X, hXd⟩ : ∃ X : Coef n, X = (obsSpan i (A : Set (Point (dn n)))).starProjection Y :=
    ⟨_, rfl⟩
  rw [← hYd, ← hXd]
  have hYm : Y ∈ obsSpan i (B : Set (Point (dn n))) := by
    rw [hYd]; exact Submodule.starProjection_apply_mem _ _
  have hXm : X ∈ obsSpan i (A : Set (Point (dn n))) := by
    rw [hXd]; exact Submodule.starProjection_apply_mem _ _
  have hYw : ‖Y‖ ≤ ‖w‖ := by
    rw [hYd]; exact Submodule.norm_starProjection_apply_le _ _
  have hXY : ⟪X, Y⟫ = ‖X‖ ^ 2 := by
    have h1 : ⟪X, Y - X⟫ = 0 := by
      rw [hXd]
      exact Submodule.inner_right_of_mem_orthogonal (Submodule.starProjection_apply_mem _ _)
        (Submodule.sub_starProjection_mem_orthogonal _)
    rw [inner_sub_right, real_inner_self_eq_norm_sq] at h1
    linarith
  have hmain := obsSpan_inner_le i hs ht hst hr A B hA hB hsep hXm hYm
  rw [← hε, hXY, abs_of_nonneg (sq_nonneg _)] at hmain
  have hXle : ‖X‖ ≤ ε * ‖Y‖ := by
    rcases eq_or_lt_of_le (norm_nonneg X) with h0 | hpos
    · rw [← h0]; positivity
    · have h2 : ‖X‖ * ‖X‖ ≤ ε * ‖Y‖ * ‖X‖ := by nlinarith
      exact le_of_mul_le_mul_right h2 hpos
  exact hXle.trans (mul_le_mul_of_nonneg_left hYw hε0)

end SampQueryLB.Dev

end

-- ==================== the statement ====================

section

open MeasureTheory OAI.LogConcaveSampling ProbabilityTheory Filter
open scoped ENNReal ContDiff RealInnerProductSpace Topology
open SampQueryLB.WarmSLC

theorem solution :
    ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n → ∀ (i : Lvl n) (s t : ℕ), 1 ≤ s → 1 ≤ t → 2 * s * t ≤ KK n →
      ∀ r : ℝ, 0 < r → ∀ A B : Finset (Point (dn n)), A.card ≤ s → B.card ≤ t →
        (∀ x ∈ A, ∀ y ∈ B, 0 < Ccut i x * Ccut i y →
          r ≤ ‖psi i x - psi i y‖ ∧ r ≤ ‖psi i x + psi i y‖) →
        ‖(obsSpan i (A : Set (Point (dn n)))).starProjection ∘L
            (obsSpan i (B : Set (Point (dn n)))).starProjection‖ ≤
          2 * Real.sqrt ((s : ℝ) * t) * Real.exp (-((KK n : ℝ) * r ^ 2 / (4 * s * t))) :=
  SampQueryLB.Dev.lemma_5_8_main

end
