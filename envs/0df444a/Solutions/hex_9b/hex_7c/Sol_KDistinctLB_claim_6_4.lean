-- Prove2me | solution 1 for KDistinctLB.claim_6_4
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:34:29.350491+00:00
-- url     : https://prove2.me/submissions/407d698b-a5c6-4e32-9aec-4bc3a1a200ca

import Mathlib
import Definitions.hex_66.hex_c4.Def_KDistinctLB_QueryModel
import Definitions.hex_4e.hex_f5.Def_KDistinctLB_HiddenProblem
import Definitions.hex_84.hex_09.Def_KDistinctLB_Knowledge
import Definitions.hex_98.hex_ca.Def_KDistinctLB_Partitions
import Definitions.hex_31.hex_02.Def_KDistinctLB_Highlighted
import Theorems.hex_ee.hex_20.Thm_KDistinctLB_claim_4_6

open Classical

open KDistinctLB

namespace KD64

variable {n q : ℕ} [NeZero q]

lemma app_apply {ι κ : Type*} [Fintype ι] (K : Matrix κ ι ℂ) (v : EuclideanSpace ℂ ι) (k : κ) :
    app K v k = ∑ i, K k i * v i := by
  simp [app, Matrix.mulVec, dotProduct]

lemma app_eq_lin {ι κ : Type*} [Fintype ι] [DecidableEq ι] (K : Matrix κ ι ℂ)
    (v : EuclideanSpace ℂ ι) : app K v = Matrix.toEuclideanLin K v := rfl

lemma zeta_eq_std (a : ZMod q) : zeta q a = ZMod.stdAddChar a := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
  rfl

lemma zeta_add (a b : ZMod q) : zeta q (a + b) = zeta q a * zeta q b := by
  simp only [zeta_eq_std, AddChar.map_add_eq_mul]

lemma norm_zeta (a : ZMod q) : ‖zeta q a‖ = 1 := by
  unfold zeta SelectiveDPT.rootPow
  have : 2 * (Real.pi : ℂ) * Complex.I * ((a.val : ℕ) : ℂ) / (q : ℂ) =
      ((2 * Real.pi * (a.val : ℝ) / (q : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

lemma star_zeta (a : ZMod q) : star (zeta q a) = zeta q (-a) := by
  have h1 : zeta q (-a) = (zeta q a)⁻¹ := by
    rw [zeta_eq_std, zeta_eq_std, AddChar.map_neg_eq_inv]
  rw [h1, Complex.inv_eq_conj (norm_zeta a)]
  rfl

lemma zeta_zero : zeta q 0 = 1 := by rw [zeta_eq_std, AddChar.map_zero_eq_one]

/-- Character sums over `ℤ_q^B` vanish for nonzero frequencies. -/
lemma char_sum_gen {B : Type*} [Fintype B] [DecidableEq B] (σ : B → ZMod q) (hσ : σ ≠ 0) :
    ∑ x : B → ZMod q, zeta q (∑ i, σ i * x i) = 0 := by
  obtain ⟨i0, hi0⟩ : ∃ i0, σ i0 ≠ 0 := by
    by_contra h
    push Not at h
    exact hσ (funext h)
  set e : B → ZMod q := Pi.single i0 1 with he
  have hge : zeta q (∑ i, σ i * e i) ≠ 1 := by
    have : ∑ i, σ i * e i = σ i0 := by
      rw [Finset.sum_eq_single i0]
      · simp [he]
      · intro b _ hb
        simp [he, Pi.single_apply, hb]
      · simp
    rw [this, zeta_eq_std]
    intro h1
    apply hi0
    rw [← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := q))] at h1
    exact ZMod.injective_stdAddChar h1
  have hshift : ∑ x : B → ZMod q, zeta q (∑ i, σ i * x i) =
      zeta q (∑ i, σ i * e i) * ∑ x : B → ZMod q, zeta q (∑ i, σ i * x i) := by
    rw [Finset.mul_sum]
    refine (Fintype.sum_equiv (Equiv.addLeft e) _ _ (fun x => ?_)).symm
    simp only [Equiv.coe_addLeft, Pi.add_apply, mul_add, Finset.sum_add_distrib, zeta_add]
  have h1 : (1 - zeta q (∑ i, σ i * e i)) * ∑ x : B → ZMod q, zeta q (∑ i, σ i * x i) = 0 := by
    rw [sub_mul, one_mul, ← hshift, sub_self]
  rcases mul_eq_zero.mp h1 with h | h
  · exact absurd (sub_eq_zero.mp h).symm hge
  · exact h

lemma char_orth {B : Type*} [Fintype B] [DecidableEq B] (τ τ' : B → ZMod q) :
    ∑ z : B → ZMod q, star (zeta q (∑ b, τ b * z b)) * zeta q (∑ b, τ' b * z b) =
      if τ = τ' then ((q : ℂ) ^ Fintype.card B) else 0 := by
  have hterm : ∀ z : B → ZMod q, star (zeta q (∑ b, τ b * z b)) * zeta q (∑ b, τ' b * z b) =
      zeta q (∑ b, (τ' - τ) b * z b) := by
    intro z
    rw [star_zeta, ← zeta_add]
    congr 1
    simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    ring
  simp only [hterm]
  by_cases h : τ = τ'
  · subst h
    simp [zeta_zero, Fintype.card_fun, ZMod.card]
  · rw [if_neg h, char_sum_gen _ (sub_ne_zero.mpr (Ne.symm h))]

/-- Plancherel for the Fourier transform on `ℤ_q^B`. -/
lemma plancherel {B : Type*} [Fintype B] [DecidableEq B] (β : (B → ZMod q) → ℂ) :
    ∑ z : B → ZMod q, ‖∑ τ, β τ * zeta q (∑ b, τ b * z b)‖ ^ 2 =
      (q : ℝ) ^ Fintype.card B * ∑ τ, ‖β τ‖ ^ 2 := by
  have h : (((∑ z : B → ZMod q, ‖∑ τ, β τ * zeta q (∑ b, τ b * z b)‖ ^ 2 : ℝ)) : ℂ) =
      (((q : ℝ) ^ Fintype.card B * ∑ τ, ‖β τ‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    simp only [← Complex.conj_mul']
    simp only [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ τ' : B → ZMod q, ∑ z : B → ZMod q, ∑ τ : B → ZMod q,
        (starRingEnd ℂ) (β τ) * (starRingEnd ℂ) (zeta q (∑ b, τ b * z b)) *
          (β τ' * zeta q (∑ b, τ' b * z b)) =
        (q : ℂ) ^ Fintype.card B * ((starRingEnd ℂ) (β τ') * β τ') := by
      intro τ'
      rw [Finset.sum_comm]
      have h2 : ∀ τ : B → ZMod q, ∑ z : B → ZMod q,
          (starRingEnd ℂ) (β τ) * (starRingEnd ℂ) (zeta q (∑ b, τ b * z b)) *
            (β τ' * zeta q (∑ b, τ' b * z b)) =
          (starRingEnd ℂ) (β τ) * β τ' *
            ∑ z : B → ZMod q, star (zeta q (∑ b, τ b * z b)) * zeta q (∑ b, τ' b * z b) := by
        intro τ
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun z _ => ?_)
        simp only [Complex.star_def]
        ring
      simp only [h2, char_orth]
      rw [Finset.sum_eq_single τ']
      · simp only [if_true]
        ring
      · intro b _ hb
        rw [if_neg hb, mul_zero]
      · simp
    simp only [this]
  exact_mod_cast h


section RF

variable {M : Type*} (part : M → Setoid (Fin n))

lemma RF_apply_same (μ : M) (τ z : Quotient (part μ) → ZMod q) :
    relaxedFourier (q := q) part μ τ ⟨μ, z⟩ =
      (((Real.sqrt ((q : ℝ) ^ numBlocks (part μ)))⁻¹ : ℝ) : ℂ) * zeta q (∑ b, τ b * z b) := by
  unfold relaxedFourier
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
    EuclideanSpace.single_apply, smul_eq_mul]
  rw [Finset.sum_eq_single z]
  · simp
  · intro b _ hb
    have : ¬ ((⟨μ, z⟩ : RelaxedIdx part q) = ⟨μ, b⟩) := by
      intro h
      apply hb
      exact (eq_of_heq (Sigma.mk.inj h).2).symm
    simp [this]
  · simp

lemma RF_apply_ne (μ μ' : M) (hμ : μ' ≠ μ) (τ : Quotient (part μ) → ZMod q)
    (z : Quotient (part μ') → ZMod q) :
    relaxedFourier (q := q) part μ τ ⟨μ', z⟩ = 0 := by
  unfold relaxedFourier
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
    EuclideanSpace.single_apply, smul_eq_mul]
  refine Finset.sum_eq_zero (fun b _ => ?_)
  have : ¬ ((⟨μ', z⟩ : RelaxedIdx part q) = ⟨μ, b⟩) := by
    intro h
    exact hμ (Sigma.mk.inj h).1
  simp [this]

end RF


lemma app_sum_smul_mat {ι κ α : Type*} [Fintype ι] [Fintype α] (c : α → ℂ)
    (K : α → Matrix κ ι ℂ) (v : EuclideanSpace ℂ ι) :
    app (∑ a, c a • K a) v = ∑ a, c a • app (K a) v := by
  simp only [app_eq_lin, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]

lemma app_diag {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℂ) (v : EuclideanSpace ℂ ι)
    (p : ι) : app (Matrix.diagonal d) v p = d p * v p := by
  rw [app_apply]
  rw [Finset.sum_eq_single p]
  · simp
  · intro b _ hb
    simp [Matrix.diagonal_apply_ne _ (Ne.symm hb)]
  · simp

lemma app_diag' {ι : Type*} [Fintype ι] (inst : DecidableEq ι) (d : ι → ℂ)
    (v : EuclideanSpace ℂ ι) (p : ι) : app (@Matrix.diagonal ι ℂ inst _ d) v p = d p * v p := by
  rw [app_apply]
  rw [Finset.sum_eq_single p]
  · simp
  · intro b _ hb
    simp [Matrix.diagonal_apply_ne _ (Ne.symm hb)]
  · simp

lemma norm_sq_eq {ι : Type*} [Fintype ι] (v : EuclideanSpace ℂ ι) :
    ‖v‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _))]


/-- Every vector of `X` is a combination of Fourier basis vectors. -/
lemma fourier_expand (φ : EuclideanSpace ℂ (Inp n q)) :
    φ = ∑ σ, (∑ y, star (KDistinctLB.fourier σ y) * φ y) • KDistinctLB.fourier σ := by
  ext x
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  have hs : star ((Real.sqrt ((q : ℝ) ^ n) : ℂ))⁻¹ = ((Real.sqrt ((q : ℝ) ^ n) : ℂ))⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  have hterm : ∀ y, ∑ σ : Inp n q, star (KDistinctLB.fourier σ y) * φ y * KDistinctLB.fourier σ x =
      φ y * (((Real.sqrt ((q : ℝ) ^ n) : ℂ))⁻¹ * ((Real.sqrt ((q : ℝ) ^ n) : ℂ))⁻¹ *
        ∑ σ : Inp n q, star (zeta q (∑ k, y k * σ k)) * zeta q (∑ k, x k * σ k)) := by
    intro y
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun σ _ => ?_)
    simp only [KDistinctLB.fourier, PiLp.toLp_apply]
    rw [star_mul', hs]
    have e1 : ∑ k, σ k * y k = ∑ k, y k * σ k := Finset.sum_congr rfl (fun k _ => mul_comm _ _)
    have e2 : ∑ k, σ k * x k = ∑ k, x k * σ k := Finset.sum_congr rfl (fun k _ => mul_comm _ _)
    rw [e1, e2]
    ring
  simp only [hterm, char_orth]
  rw [Finset.sum_eq_single x]
  · simp only [if_true]
    have hpos : (0 : ℝ) < (q : ℝ) ^ n := by
      have := NeZero.ne q
      positivity
    have hsq : ((Real.sqrt ((q : ℝ) ^ n) : ℂ))⁻¹ * ((Real.sqrt ((q : ℝ) ^ n) : ℂ))⁻¹ *
        (q : ℂ) ^ Fintype.card (Fin n) = 1 := by
      rw [Fintype.card_fin, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hpos.le]
      push_cast
      have : (q : ℂ) ^ n ≠ 0 := by exact_mod_cast hpos.ne'
      field_simp
    rw [hsq, mul_one]
  · intro y _ hy
    rw [if_neg hy, mul_zero, mul_zero]
  · simp

/-- Norm of a per-type (pseudo-)knowledge operator via Claim 4.6 and Parseval. -/
lemma norm_knowOpT {M R : Type*} [Fintype M] [Fintype R] (part : M → Setoid (Fin n))
    (pM : M → ℝ) (correct : M → R → Prop) (μ : M) (hμ : 0 < pM μ) (α : Inp n q → ℂ)
    (L : M → Set (Finset (Fin n))) :
    ‖app ((relaxedProblem (q := q) part pM correct).knowOpT L μ) (∑ σ, α σ • KDistinctLB.fourier σ)‖ ^ 2 =
      ∑ τ : Quotient (part μ) → ZMod q, ‖∑ σ ∈ SsetL (part μ) (L μ) τ, α σ‖ ^ 2 := by
  rw [(claim_4_6 (q := q) part pM correct μ hμ α L).2]
  rw [norm_sq_eq, Fintype.sum_sigma, Finset.sum_eq_single μ]
  · have hco : ∀ z : Quotient (part μ) → ZMod q,
        (∑ τ : Quotient (part μ) → ZMod q,
          (∑ σ ∈ SsetL (part μ) (L μ) τ, α σ) • relaxedFourier (q := q) part μ τ) ⟨μ, z⟩ =
        (((Real.sqrt ((q : ℝ) ^ numBlocks (part μ)))⁻¹ : ℝ) : ℂ) *
          ∑ τ, (∑ σ ∈ SsetL (part μ) (L μ) τ, α σ) * zeta q (∑ b, τ b * z b) := by
      intro z
      simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        RF_apply_same, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun τ _ => ?_)
      ring
    simp only [hco, norm_mul, mul_pow]
    rw [← Finset.mul_sum, plancherel (fun τ => ∑ σ ∈ SsetL (part μ) (L μ) τ, α σ)]
    have hq : (0 : ℝ) < q := by
      have := NeZero.ne q
      exact_mod_cast Nat.pos_of_ne_zero this
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
      inv_pow, Real.sq_sqrt (pow_nonneg hq.le _), ← mul_assoc]
    unfold numBlocks
    have : (0 : ℝ) < (q : ℝ) ^ Fintype.card (Quotient (part μ)) := pow_pos hq _
    field_simp
  · intro μ' _ hμ'
    refine Finset.sum_eq_zero (fun z _ => ?_)
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      RF_apply_ne part μ μ' hμ', mul_zero, Finset.sum_const_zero, norm_zero]
    norm_num
  · simp


/-! ### Splitting off `i` -/

section Split

variable (μ : Setoid (Fin n)) (i : Fin n)

lemma blk_split_eq_iff (j k : Fin n) :
    blk (splitSetoid μ i) j = blk (splitSetoid μ i) k ↔ (blk μ j = blk μ k ∧ (j = i ↔ k = i)) := by
  simp only [blk, Quotient.eq]
  unfold splitSetoid
  rw [Setoid.inf_iff_and, Setoid.ker_def]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    simpa using h2
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    simpa using h2

lemma blk_split_ne (j : Fin n) (hj : j ≠ i) : blk (splitSetoid μ i) j ≠ blk (splitSetoid μ i) i := by
  intro h
  rw [blk_split_eq_iff] at h
  exact hj (h.2.mpr rfl)

/-- The block map `Quotient (split μ i) → Quotient μ`. -/
def proj : Quotient (splitSetoid μ i) → Quotient μ :=
  Quotient.lift (fun j => blk μ j) (fun a b h => Quotient.sound (Setoid.inf_iff_and.mp h).1)

lemma proj_blk (j : Fin n) : proj μ i (blk (splitSetoid μ i) j) = blk μ j := rfl

lemma blockSet_split_self : blockSet (splitSetoid μ i) (blk (splitSetoid μ i) i) = {i} := by
  ext k
  simp only [blockSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  rw [blk_split_eq_iff]
  constructor
  · rintro ⟨_, h⟩
    exact h.mpr rfl
  · rintro rfl
    exact ⟨rfl, Iff.rfl⟩

lemma blockSet_split_ne (j : Fin n) (hj : j ≠ i) :
    blockSet (splitSetoid μ i) (blk (splitSetoid μ i) j) = (blockSet μ (blk μ j)).erase i := by
  ext k
  simp only [blockSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
  rw [blk_split_eq_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun hk => hj (h2.mp hk), h1⟩
  · rintro ⟨hk, h1⟩
    exact ⟨h1, ⟨fun h => absurd h hk, fun h => absurd h hj⟩⟩

lemma tauOf_split_self (σ : Inp n q) :
    tauOf (splitSetoid μ i) σ (blk (splitSetoid μ i) i) = σ i := by
  simp only [tauOf, blockSet_split_self, Finset.sum_singleton]

lemma tauOf_split_ne (σ : Inp n q) (hσ : σ i = 0) (j : Fin n) (hj : j ≠ i) :
    tauOf (splitSetoid μ i) σ (blk (splitSetoid μ i) j) = tauOf μ σ (blk μ j) := by
  simp only [tauOf, blockSet_split_ne μ i j hj]
  exact Finset.sum_erase _ hσ

/-- `τ₂ ↦ τ₁`: the value of the highlighted block moves to `B \ {i}`, and `{i} ↦ 0`. -/
noncomputable def fmap (τ : Quotient μ → ZMod q) : Quotient (splitSetoid μ i) → ZMod q :=
  fun b => if b = blk (splitSetoid μ i) i then 0 else τ (proj μ i b)

lemma tau_equiv (hB : ∃ j0, j0 ≠ i ∧ blk μ j0 = blk μ i) (σ : Inp n q)
    (τ : Quotient μ → ZMod q) :
    tauOf (splitSetoid μ i) σ = fmap μ i τ ↔ (tauOf μ σ = τ ∧ σ i = 0) := by
  constructor
  · intro h
    have hσi : σ i = 0 := by
      have := congrFun h (blk _ i)
      rw [tauOf_split_self, fmap, if_pos rfl] at this
      exact this
    refine ⟨?_, hσi⟩
    funext c
    induction c using Quotient.inductionOn with
    | h j =>
      obtain ⟨j', hj', hj'b⟩ : ∃ j', j' ≠ i ∧ blk μ j' = blk μ j := by
        by_cases hj : j = i
        · obtain ⟨j0, hj0, hj0b⟩ := hB
          exact ⟨j0, hj0, by rw [hj0b, hj]⟩
        · exact ⟨j, hj, rfl⟩
      have := congrFun h (blk _ j')
      rw [tauOf_split_ne μ i σ hσi j' hj', fmap, if_neg (blk_split_ne μ i j' hj'), proj_blk] at this
      rw [hj'b] at this
      exact this
  · rintro ⟨h, hσi⟩
    funext b
    induction b using Quotient.inductionOn with
    | h j =>
      by_cases hj : j = i
      · subst hj
        rw [tauOf_split_self, fmap, if_pos rfl, hσi]
      · rw [tauOf_split_ne μ i σ hσi j hj, fmap, if_neg (blk_split_ne μ i j hj), proj_blk, h]

lemma fmap_inj (hB : ∃ j0, j0 ≠ i ∧ blk μ j0 = blk μ i) :
    Function.Injective (fmap (q := q) μ i) := by
  intro τ τ' h
  funext c
  induction c using Quotient.inductionOn with
  | h j =>
    obtain ⟨j', hj', hj'b⟩ : ∃ j', j' ≠ i ∧ blk μ j' = blk μ j := by
      by_cases hj : j = i
      · obtain ⟨j0, hj0, hj0b⟩ := hB
        exact ⟨j0, hj0, by rw [hj0b, hj]⟩
      · exact ⟨j, hj, rfl⟩
    have := congrFun h (blk _ j')
    simp only [fmap, if_neg (blk_split_ne μ i j' hj'), proj_blk] at this
    rw [hj'b] at this
    exact this

end Split

end KD64

open KD64 in
/-- **Claim 6.4** (arXiv:2604.05133v2, p. 35). -/
theorem solution {n q : ℕ} [NeZero q] (Mc : Finset (HPart n)) (pM : Mc → ℝ)
    (hpos : ∀ μ, 0 < pM μ) (μ₂ μ₁ : Mc) (i : Fin n) (hhl : IsHighlighted μ₂.1)
    (hs : IsSplitOff μ₂.1 μ₁.1 i) (φ : EuclideanSpace ℂ (Inp n q)) :
    ‖app ((hlProblem (q := q) Mc pM).knowOpT (Ldel (hlKS Mc) i) μ₂) φ‖ ≤
      ‖app ((hlProblem (q := q) Mc pM).knowOpT (hlKS Mc) μ₁) φ‖ := by
  obtain ⟨⟨P1, B1⟩, hmem1⟩ := μ₁
  obtain ⟨hcard, hi, heq⟩ := hs
  simp only [splitOff, Prod.mk.injEq] at heq
  obtain ⟨rfl, rfl⟩ := heq
  -- the highlighted block of `μ₂` is the block of `i`, and it has a second element
  obtain ⟨b, hb⟩ := hhl
  have hB : ∃ j0, j0 ≠ i ∧ blk μ₂.1.1 j0 = blk μ₂.1.1 i := by
    obtain ⟨j0, hj0, hne⟩ := Finset.exists_mem_ne (by omega : 1 < μ₂.1.2.card) i
    refine ⟨j0, hne, ?_⟩
    have h1 : j0 ∈ blockSet μ₂.1.1 b := hb ▸ hj0
    have h2 : i ∈ blockSet μ₂.1.1 b := hb ▸ hi
    simp only [blockSet, Finset.mem_filter] at h1 h2
    rw [h1.2, h2.2]
  -- expand `φ` in the Fourier basis
  rw [fourier_expand φ]
  set α : Inp n q → ℂ := fun σ => ∑ y, star (KDistinctLB.fourier σ y) * φ y with hα
  -- the two index sets correspond under `τ₂ ↦ τ₁`
  have hset : ∀ τ2 : Quotient μ₂.1.1 → ZMod q,
      SsetL μ₂.1.1 (Ldel (hlKS Mc) i μ₂) τ2 =
        SsetL (splitSetoid μ₂.1.1 i) (hlKS Mc ⟨(splitSetoid μ₂.1.1 i, μ₂.1.2.erase i), hmem1⟩)
          (fmap μ₂.1.1 i τ2) := by
    intro τ2
    ext σ
    simp only [SsetL, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [tau_equiv μ₂.1.1 i hB σ τ2]
    simp only [Ldel, hlKS, hlL, Set.mem_setOf_eq]
    have hsupp : σ i = 0 ↔ i ∉ supp σ := by simp [supp]
    constructor
    · rintro ⟨h1, h2, h3⟩
      have hni : i ∉ supp σ := by
        intro hmem
        apply h2
        intro x hx
        have := h3 hx
        rw [Finset.mem_insert] at this
        rcases this with h | h
        · rw [h]
          exact hmem
        · exact h
      refine ⟨⟨h1, hsupp.mpr hni⟩, ?_⟩
      intro x hx
      rw [Finset.mem_erase] at hx
      have := h3 hx.2
      rw [Finset.mem_insert] at this
      rcases this with h | h
      · exact absurd h hx.1
      · exact h
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨h1, ?_, ?_⟩
      · intro hsub
        exact (hsupp.mp h2) (hsub hi)
      · intro x hx
        rw [Finset.mem_insert]
        by_cases hxi : x = i
        · left
          exact hxi
        · right
          exact h3 (Finset.mem_erase.mpr ⟨hxi, hx⟩)
  have key : ‖app ((hlProblem (q := q) Mc pM).knowOpT (Ldel (hlKS Mc) i) μ₂)
        (∑ σ, α σ • KDistinctLB.fourier σ)‖ ^ 2 ≤
      ‖app ((hlProblem (q := q) Mc pM).knowOpT (hlKS Mc)
        ⟨(splitSetoid μ₂.1.1 i, μ₂.1.2.erase i), hmem1⟩) (∑ σ, α σ • KDistinctLB.fourier σ)‖ ^ 2 := by
    unfold hlProblem
    rw [norm_knowOpT (q := q) (fun μ : Mc => μ.1.1) pM (fun μ ρ => μ.1.2 = ρ) μ₂ (hpos μ₂) α,
      norm_knowOpT (q := q) (fun μ : Mc => μ.1.1) pM (fun μ ρ => μ.1.2 = ρ) _ (hpos _) α]
    show ∑ τ2 : Quotient μ₂.1.1 → ZMod q, ‖∑ σ ∈ SsetL μ₂.1.1 (Ldel (hlKS Mc) i μ₂) τ2, α σ‖ ^ 2 ≤
      ∑ τ1 : Quotient (splitSetoid μ₂.1.1 i) → ZMod q,
        ‖∑ σ ∈ SsetL (splitSetoid μ₂.1.1 i)
          (hlKS Mc ⟨(splitSetoid μ₂.1.1 i, μ₂.1.2.erase i), hmem1⟩) τ1, α σ‖ ^ 2
    calc ∑ τ2 : Quotient μ₂.1.1 → ZMod q, ‖∑ σ ∈ SsetL μ₂.1.1 (Ldel (hlKS Mc) i μ₂) τ2, α σ‖ ^ 2
        = ∑ τ2 : Quotient μ₂.1.1 → ZMod q, ‖∑ σ ∈ SsetL (splitSetoid μ₂.1.1 i)
            (hlKS Mc ⟨(splitSetoid μ₂.1.1 i, μ₂.1.2.erase i), hmem1⟩)
            (fmap μ₂.1.1 i τ2), α σ‖ ^ 2 := by
          refine Finset.sum_congr rfl (fun τ2 _ => ?_)
          rw [hset τ2]
      _ = ∑ τ1 ∈ Finset.univ.image (fmap (q := q) μ₂.1.1 i), ‖∑ σ ∈ SsetL (splitSetoid μ₂.1.1 i)
            (hlKS Mc ⟨(splitSetoid μ₂.1.1 i, μ₂.1.2.erase i), hmem1⟩) τ1, α σ‖ ^ 2 := by
          rw [Finset.sum_image (fun x _ y _ h => fmap_inj μ₂.1.1 i hB h)]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun _ _ _ => sq_nonneg _)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp key
