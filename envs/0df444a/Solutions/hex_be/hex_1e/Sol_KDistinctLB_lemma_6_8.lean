-- Prove2me | solution 1 for KDistinctLB.lemma_6_8
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:01:44.305314+00:00
-- url     : https://prove2.me/submissions/d94b905d-8d81-4c13-a052-e5a5c11a8230

import Mathlib
import Definitions.hex_66.hex_c4.Def_KDistinctLB_QueryModel
import Definitions.hex_4e.hex_f5.Def_KDistinctLB_HiddenProblem
import Definitions.hex_84.hex_09.Def_KDistinctLB_Knowledge
import Definitions.hex_98.hex_ca.Def_KDistinctLB_Partitions
import Definitions.hex_31.hex_02.Def_KDistinctLB_Highlighted
import Theorems.hex_ee.hex_20.Thm_KDistinctLB_claim_4_6

open Classical

open KDistinctLB

namespace KD68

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


/-! ### The `S_n`-action on highlighted partitions -/

section Orbit

lemma permHPart_mul (π τ : Equiv.Perm (Fin n)) (h : HPart n) :
    permHPart (π * τ) h = permHPart π (permHPart τ h) := by
  unfold permHPart permPart
  refine Prod.ext ?_ ?_
  · ext x y
    simp only [Setoid.comap_rel, Equiv.Perm.mul_def, Equiv.symm_trans_apply]
  · simp only [Finset.map_map]
    rfl

lemma permHPart_splitOff (π : Equiv.Perm (Fin n)) (h : HPart n) (i : Fin n) :
    permHPart π (splitOff h i) = splitOff (permHPart π h) (π i) := by
  unfold permHPart permPart splitOff splitSetoid
  refine Prod.ext ?_ ?_
  · ext x y
    simp only [Setoid.comap_rel, Setoid.inf_iff_and, Setoid.ker_def]
    have hx : (π.symm x = i) ↔ (x = π i) := Equiv.symm_apply_eq π
    have hy : (π.symm y = i) ↔ (y = π i) := Equiv.symm_apply_eq π
    simp only [decide_eq_decide, hx, hy]
  · simp only [Finset.map_erase]
    rfl

lemma mem_block_iff (h : HPart n) (hhl : IsHighlighted h) (i : Fin n) (hi : i ∈ h.2)
    (y : Fin n) : y ∈ h.2 ↔ h.1 y i := by
  obtain ⟨b, hb⟩ := hhl
  rw [hb] at hi ⊢
  simp only [blockSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  rw [← hi, blk, blk, Quotient.eq]

lemma permHPart_swap_fix (h : HPart n) (hhl : IsHighlighted h) (a b : Fin n)
    (ha : a ∈ h.2) (hb : b ∈ h.2) : permHPart (Equiv.swap a b) h = h := by
  have hrel : ∀ x, h.1 (Equiv.swap a b x) x := by
    intro x
    by_cases hxa : x = a
    · subst hxa
      rw [Equiv.swap_apply_left]
      exact ((mem_block_iff h hhl x ha b).mp hb)
    by_cases hxb : x = b
    · subst hxb
      rw [Equiv.swap_apply_right]
      exact ((mem_block_iff h hhl x hb a).mp ha)
    rw [Equiv.swap_apply_of_ne_of_ne hxa hxb]
  unfold permHPart permPart
  refine Prod.ext ?_ ?_
  · ext x y
    simp only [Setoid.comap_rel, Equiv.symm_swap]
    constructor
    · intro hxy
      exact h.1.trans (h.1.symm (hrel x)) (h.1.trans hxy (hrel y))
    · intro hxy
      exact h.1.trans (hrel x) (h.1.trans hxy (h.1.symm (hrel y)))
  · ext y
    simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨x, hx, rfl⟩
      by_cases hxa : x = a
      · subst hxa
        rw [Equiv.swap_apply_left]
        exact hb
      by_cases hxb : x = b
      · subst hxb
        rw [Equiv.swap_apply_right]
        exact ha
      rw [Equiv.swap_apply_of_ne_of_ne hxa hxb]
      exact hx
    · intro hy
      refine ⟨Equiv.swap a b y, ?_, Equiv.swap_apply_self _ _ _⟩
      by_cases hya : y = a
      · subst hya
        rw [Equiv.swap_apply_left]
        exact hb
      by_cases hyb : y = b
      · subst hyb
        rw [Equiv.swap_apply_right]
        exact ha
      rw [Equiv.swap_apply_of_ne_of_ne hya hyb]
      exact hy

lemma permHPart_one (h : HPart n) : permHPart 1 h = h := by
  unfold permHPart permPart
  refine Prod.ext ?_ ?_
  · ext x y
    simp only [Setoid.comap_rel]
    rfl
  · ext y
    simp only [Finset.mem_map_equiv]
    rfl

lemma mem_horbit {h μ : HPart n} : μ ∈ horbit h ↔ ∃ π : Equiv.Perm (Fin n), permHPart π h = μ := by
  simp [horbit]

lemma isHighlighted_perm (π : Equiv.Perm (Fin n)) (h : HPart n) (hhl : IsHighlighted h) :
    IsHighlighted (permHPart π h) := by
  obtain ⟨b, hb⟩ := hhl
  induction b using Quotient.inductionOn with
  | h j =>
    refine ⟨blk (permPart π h.1) (π j), ?_⟩
    unfold permHPart
    rw [hb]
    ext y
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, blockSet, Finset.mem_filter,
      Finset.mem_univ, true_and, blk, Quotient.eq]
    unfold permPart
    rw [Setoid.comap_rel, Equiv.symm_apply_apply]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [Equiv.symm_apply_apply]
      exact hx
    · intro hy
      exact ⟨π.symm y, hy, Equiv.apply_symm_apply _ _⟩

lemma card_perm (π : Equiv.Perm (Fin n)) (h : HPart n) : (permHPart π h).2.card = h.2.card := by
  simp [permHPart]

/-- Splitting a member of the orbit of `μ₂` lands in the orbit of `μ₁`. -/
lemma splitOff_mem_horbit (μ₂ : HPart n) (i : Fin n) (hhl : IsHighlighted μ₂) (hi : i ∈ μ₂.2)
    (μ : HPart n) (hμ : μ ∈ horbit μ₂) (i' : Fin n) (hi' : i' ∈ μ.2) :
    splitOff μ i' ∈ horbit (splitOff μ₂ i) := by
  obtain ⟨π, rfl⟩ := mem_horbit.mp hμ
  simp only [permHPart, Finset.mem_map, Equiv.coe_toEmbedding] at hi'
  obtain ⟨j, hj, rfl⟩ := hi'
  rw [mem_horbit]
  refine ⟨π * Equiv.swap i j, ?_⟩
  rw [permHPart_mul, permHPart_splitOff (Equiv.swap i j), Equiv.swap_apply_left,
    permHPart_swap_fix μ₂ hhl i j hi hj, permHPart_splitOff]

/-- The split relation recovers the partition. -/
lemma rel_iff_split (h : HPart n) (hhl : IsHighlighted h) (i : Fin n) (hi : i ∈ h.2) (x y : Fin n) :
    h.1 x y ↔ (splitSetoid h.1 i x y ∨ (x = i ∧ y ∈ h.2) ∨ (y = i ∧ x ∈ h.2)) := by
  have hB := mem_block_iff h hhl i hi
  unfold splitSetoid
  rw [Setoid.inf_iff_and, Setoid.ker_def]
  constructor
  · intro hxy
    by_cases hx : x = i
    · by_cases hy : y = i
      · left
        exact ⟨hxy, by simp [hx, hy]⟩
      · right; left
        subst hx
        exact ⟨rfl, (hB y).mpr (h.1.symm hxy)⟩
    · by_cases hy : y = i
      · right; right
        subst hy
        exact ⟨rfl, (hB x).mpr hxy⟩
      · left
        exact ⟨hxy, by simp [hx, hy]⟩
  · rintro (⟨hxy, _⟩ | ⟨rfl, hy⟩ | ⟨rfl, hx⟩)
    · exact hxy
    · exact h.1.symm ((hB y).mp hy)
    · exact (hB x).mp hx

lemma splitOff_inj (μ μ' : HPart n) (hhl : IsHighlighted μ) (hhl' : IsHighlighted μ')
    (i : Fin n) (hi : i ∈ μ.2) (hi' : i ∈ μ'.2) (heq : splitOff μ i = splitOff μ' i) : μ = μ' := by
  simp only [splitOff, Prod.mk.injEq] at heq
  obtain ⟨h1, h2⟩ := heq
  have hB : μ.2 = μ'.2 := by
    rw [← Finset.insert_erase hi, ← Finset.insert_erase hi', h2]
  refine Prod.ext ?_ hB
  ext x y
  rw [rel_iff_split μ hhl i hi, rel_iff_split μ' hhl' i hi', h1, hB]

end Orbit


/-! ### Analytic part -/

/-- The core of Claim 6.4, for an arbitrary pair of collections. -/
lemma split_sum_le (h h1 : HPart n) (i : Fin n) (hhl : IsHighlighted h) (hcard : 2 ≤ h.2.card)
    (hi : i ∈ h.2) (heq : h1 = splitOff h i) (α : Inp n q → ℂ) :
    ∑ τ2 : Quotient h.1 → ZMod q,
        ‖∑ σ ∈ SsetL h.1 {S | S ∉ hlL h ∧ insert i S ∈ hlL h} τ2, α σ‖ ^ 2 ≤
      ∑ τ1 : Quotient h1.1 → ZMod q, ‖∑ σ ∈ SsetL h1.1 (hlL h1) τ1, α σ‖ ^ 2 := by
  subst heq
  obtain ⟨b, hb⟩ := hhl
  have hB : ∃ j0, j0 ≠ i ∧ blk h.1 j0 = blk h.1 i := by
    obtain ⟨j0, hj0, hne⟩ := Finset.exists_mem_ne (by omega : 1 < h.2.card) i
    refine ⟨j0, hne, ?_⟩
    have h1 : j0 ∈ blockSet h.1 b := hb ▸ hj0
    have h2 : i ∈ blockSet h.1 b := hb ▸ hi
    simp only [blockSet, Finset.mem_filter] at h1 h2
    rw [h1.2, h2.2]
  have hset : ∀ τ2 : Quotient h.1 → ZMod q,
      SsetL h.1 {S | S ∉ hlL h ∧ insert i S ∈ hlL h} τ2 =
        SsetL (splitSetoid h.1 i) (hlL (splitOff h i)) (fmap h.1 i τ2) := by
    intro τ2
    ext σ
    simp only [SsetL, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [tau_equiv h.1 i hB σ τ2]
    simp only [hlL, splitOff, Set.mem_setOf_eq]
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
  calc ∑ τ2 : Quotient h.1 → ZMod q,
        ‖∑ σ ∈ SsetL h.1 {S | S ∉ hlL h ∧ insert i S ∈ hlL h} τ2, α σ‖ ^ 2
      = ∑ τ2 : Quotient h.1 → ZMod q, ‖∑ σ ∈ SsetL (splitSetoid h.1 i) (hlL (splitOff h i))
          (fmap h.1 i τ2), α σ‖ ^ 2 := by
        refine Finset.sum_congr rfl (fun τ2 _ => ?_)
        rw [hset τ2]
    _ = ∑ τ1 ∈ Finset.univ.image (fmap (q := q) h.1 i),
          ‖∑ σ ∈ SsetL (splitSetoid h.1 i) (hlL (splitOff h i)) τ1, α σ‖ ^ 2 := by
        rw [Finset.sum_image (fun x _ y _ hxy => fmap_inj h.1 i hB hxy)]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => sq_nonneg _)

lemma knowOpT_apply_ne {M I R : Type*} [Fintype M] [Fintype I] [Fintype R]
    (P : HiddenProblem n q M I R) (L : M → Set (Finset (Fin n))) (μ : M)
    (φ : EuclideanSpace ℂ (Inp n q)) (j : I) (hj : P.typ j ≠ μ) :
    app (P.knowOpT L μ) φ j = 0 := by
  rw [app_apply]
  refine Finset.sum_eq_zero (fun x _ => ?_)
  have hkx : (P.knowOpT L μ) j x = ∑ y, P.UpsT μ j y * fourierProj (q := q) (L μ) y x := rfl
  rw [hkx, Finset.sum_eq_zero, zero_mul]
  intro y _
  rw [HiddenProblem.UpsT, if_neg (fun h => hj h.1), zero_mul]

/-- The blocks `Y_μ` are orthogonal: `‖Υ^△ϕ‖² = Σ_μ p_μ ‖Υ^△_μ ϕ‖²`. -/
lemma norm_knowOp_sq {M I R : Type*} [Fintype M] [Fintype I] [Fintype R]
    (P : HiddenProblem n q M I R) (hP : ∀ j, 0 ≤ P.prob j) (L : M → Set (Finset (Fin n)))
    (φ : EuclideanSpace ℂ (Inp n q)) :
    ‖app (P.knowOp L) φ‖ ^ 2 = ∑ μ, P.typeProb μ * ‖app (P.knowOpT L μ) φ‖ ^ 2 := by
  have hcoord : ∀ j, app (P.knowOp L) φ j =
      ((Real.sqrt (P.typeProb (P.typ j)) : ℝ) : ℂ) * app (P.knowOpT L (P.typ j)) φ j := by
    intro j
    unfold HiddenProblem.knowOp
    rw [app_sum_smul_mat]
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single (P.typ j)]
    · intro μ _ hμ
      rw [knowOpT_apply_ne P L μ φ j (Ne.symm hμ), mul_zero]
    · simp
  have htp : ∀ μ, 0 ≤ P.typeProb μ := fun μ =>
    Finset.sum_nonneg (fun j _ => by split_ifs <;> simp [hP j])
  rw [norm_sq_eq]
  simp only [hcoord, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (htp _)]
  simp only [norm_sq_eq (app (P.knowOpT L _) φ), Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Finset.sum_eq_single (P.typ j)]
  · intro μ _ hμ
    rw [knowOpT_apply_ne P L μ φ j (Ne.symm hμ), norm_zero]
    ring
  · simp

lemma norm_psiDel_sq {M I R : Type*} [Fintype M] [Fintype I] [Fintype R]
    (P : HiddenProblem n q M I R) (L : M → Set (Finset (Fin n))) {W : Type*} [Fintype W]
    [DecidableEq W] (ψ : EuclideanSpace ℂ (Inp n q × Reg n q W)) :
    ‖app (P.psiDel (W := W) L) ψ‖ ^ 2 = ∑ a : Reg n q W,
      ‖app (P.knowOp (Ldel L a.1.1)) (WithLp.toLp 2 (fun x => ψ (x, a)))‖ ^ 2 := by
  have hco : ∀ (j : I) (a : Reg n q W), app (P.psiDel (W := W) L) ψ (j, a) =
      app (P.knowOp (Ldel L a.1.1)) (WithLp.toLp 2 (fun x => ψ (x, a))) j := by
    intro j a
    rw [app_apply, app_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.sum_eq_single a]
    · simp [HiddenProblem.psiDel]
    · intro a' _ ha'
      simp [HiddenProblem.psiDel, Ne.symm ha']
    · simp
  rw [norm_sq_eq, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [norm_sq_eq]
  simp only [hco]

lemma norm_liftA_sq {ι κ : Type*} [Fintype ι] [Fintype κ] (K : Matrix κ ι ℂ) {W : Type*}
    [Fintype W] [DecidableEq W] (ψ : EuclideanSpace ℂ (ι × Reg n q W)) :
    ‖app (liftA K) ψ‖ ^ 2 = ∑ a : Reg n q W, ‖app K (WithLp.toLp 2 (fun x => ψ (x, a)))‖ ^ 2 := by
  have hco : ∀ (j : κ) (a : Reg n q W), app (liftA K) ψ (j, a) =
      app K (WithLp.toLp 2 (fun x => ψ (x, a))) j := by
    intro j a
    rw [app_apply, app_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.sum_eq_single a]
    · simp [liftA, Matrix.kroneckerMap_apply, Matrix.one_apply]
    · intro a' _ ha'
      simp [liftA, Matrix.kroneckerMap_apply, Matrix.one_apply, Ne.symm ha']
    · simp
  rw [norm_sq_eq, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [norm_sq_eq]
  simp only [hco]

lemma typeProb_hlUniform (Mc : Finset (HPart n)) (μ : Mc) :
    (hlUniform (q := q) Mc).typeProb μ = 1 / (Mc.card : ℝ) := by
  have hq : (0 : ℝ) < q := by
    have := NeZero.ne q
    exact_mod_cast Nat.pos_of_ne_zero this
  simp only [HiddenProblem.typeProb, hlUniform, hlProblem, relaxedProblem]
  rw [Fintype.sum_sigma, Finset.sum_eq_single μ]
  · simp only [if_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [Fintype.card_fun, ZMod.card]
    have hqn : (0 : ℝ) < (q : ℝ) ^ numBlocks μ.1.1 := pow_pos hq _
    unfold numBlocks at hqn ⊢
    push_cast
    field_simp
  · intro b _ hb
    simp [hb]
  · simp

lemma prob_hlUniform_nonneg (Mc : Finset (HPart n)) :
    ∀ j, 0 ≤ (hlUniform (q := q) Mc).prob j := by
  intro j
  simp only [hlUniform, hlProblem, relaxedProblem]
  positivity

lemma card_suppB_le (μ : Setoid (Fin n)) (σ : Inp n q) :
    (suppB μ (tauOf μ σ)).card ≤ (supp σ).card := by
  have hsub : suppB μ (tauOf μ σ) ⊆ (supp σ).image (blk μ) := by
    intro b hb
    rw [suppB, Finset.mem_filter] at hb
    have hb2 : ∑ i ∈ blockSet μ b, σ i ≠ 0 := hb.2
    obtain ⟨i, hi, hσi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb2
    rw [blockSet, Finset.mem_filter] at hi
    rw [Finset.mem_image]
    refine ⟨i, ?_, hi.2⟩
    rw [supp, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hσi⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le


/-! ### Lemma 6.8 specific -/

/-- `Υ_μ` norm via Claim 4.6 (first part) and Parseval. -/
lemma norm_UpsT {M R : Type*} [Fintype M] [Fintype R] (part : M → Setoid (Fin n))
    (pM : M → ℝ) (correct : M → R → Prop) (μ : M) (hμ : 0 < pM μ) (α : Inp n q → ℂ) :
    ‖app ((relaxedProblem (q := q) part pM correct).UpsT μ) (∑ σ, α σ • KDistinctLB.fourier σ)‖ ^ 2 =
      ∑ τ : Quotient (part μ) → ZMod q, ‖∑ σ ∈ Sset (part μ) τ, α σ‖ ^ 2 := by
  rw [(claim_4_6 (q := q) part pM correct μ hμ α (fun _ => ∅)).1]
  rw [norm_sq_eq, Fintype.sum_sigma, Finset.sum_eq_single μ]
  · have hco : ∀ z : Quotient (part μ) → ZMod q,
        (∑ τ : Quotient (part μ) → ZMod q,
          (∑ σ ∈ Sset (part μ) τ, α σ) • relaxedFourier (q := q) part μ τ) ⟨μ, z⟩ =
        (((Real.sqrt ((q : ℝ) ^ numBlocks (part μ)))⁻¹ : ℝ) : ℂ) *
          ∑ τ, (∑ σ ∈ Sset (part μ) τ, α σ) * zeta q (∑ b, τ b * z b) := by
      intro z
      simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        RF_apply_same, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun τ _ => ?_)
      ring
    simp only [hco, norm_mul, mul_pow]
    rw [← Finset.mul_sum, plancherel (fun τ => ∑ σ ∈ Sset (part μ) τ, α σ)]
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

lemma UpsT_apply_ne {M I R : Type*} [Fintype M] [Fintype I] [Fintype R]
    (P : HiddenProblem n q M I R) (μ : M) (φ : EuclideanSpace ℂ (Inp n q)) (j : I)
    (hj : P.typ j ≠ μ) : app (P.UpsT μ) φ j = 0 := by
  rw [app_apply]
  refine Finset.sum_eq_zero (fun x _ => ?_)
  rw [HiddenProblem.UpsT, if_neg (fun h => hj h.1), zero_mul]

/-- `‖Υϕ‖² = Σ_μ p_μ ‖Υ_μ ϕ‖²` when all types have positive probability. -/
lemma norm_Ups_sq {M I R : Type*} [Fintype M] [Fintype I] [Fintype R]
    (P : HiddenProblem n q M I R) (hP : ∀ j, 0 ≤ P.prob j) (hpos : ∀ μ, 0 < P.typeProb μ)
    (φ : EuclideanSpace ℂ (Inp n q)) :
    ‖app P.Ups φ‖ ^ 2 = ∑ μ, P.typeProb μ * ‖app (P.UpsT μ) φ‖ ^ 2 := by
  have hq : (0 : ℝ) ≤ (q : ℝ) ^ n := pow_nonneg (Nat.cast_nonneg _) _
  have hcoord : ∀ j, app P.Ups φ j =
      ((Real.sqrt (P.typeProb (P.typ j)) : ℝ) : ℂ) * app (P.UpsT (P.typ j)) φ j := by
    intro j
    rw [app_apply, app_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    simp only [HiddenProblem.Ups, HiddenProblem.UpsT, true_and]
    by_cases hx : P.str j = x
    · rw [if_pos hx, if_pos hx, ← mul_assoc, ← Complex.ofReal_mul, ← Real.sqrt_mul (hpos _).le,
        mul_div_cancel₀ _ (hpos _).ne']
    · rw [if_neg hx, if_neg hx]
      ring
  rw [norm_sq_eq]
  simp only [hcoord, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (hpos _).le]
  simp only [norm_sq_eq (app (P.UpsT _) φ), Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Finset.sum_eq_single (P.typ j)]
  · intro μ _ hμ
    rw [UpsT_apply_ne P μ φ j (Ne.symm hμ), norm_zero]
    ring
  · simp

lemma typeProb_plainUniform (Mc : Finset (Setoid (Fin n))) (μ : Mc) :
    (plainUniform (q := q) Mc).typeProb μ = 1 / (Mc.card : ℝ) := by
  have hq : (0 : ℝ) < q := by
    have := NeZero.ne q
    exact_mod_cast Nat.pos_of_ne_zero this
  simp only [HiddenProblem.typeProb, plainUniform, relaxedUniform, relaxedProblem]
  rw [Fintype.sum_sigma, Finset.sum_eq_single μ]
  · simp only [if_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [Fintype.card_fun, ZMod.card]
    have hqn : (0 : ℝ) < (q : ℝ) ^ numBlocks μ.1 := pow_pos hq _
    unfold numBlocks at hqn ⊢
    simp only [id]
    push_cast
    field_simp
  · intro b _ hb
    simp [hb]
  · simp

lemma prob_plainUniform_nonneg (Mc : Finset (Setoid (Fin n))) :
    ∀ j, 0 ≤ (plainUniform (q := q) Mc).prob j := by
  intro j
  simp only [plainUniform, relaxedUniform, relaxedProblem]
  positivity


/-! ### Singletons and the orbits -/

/-- The singletons of a partition. -/
noncomputable def singletons (μ : Setoid (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun b => blockSet μ (blk μ b) = {b}

lemma mem_singletons (μ : Setoid (Fin n)) (b : Fin n) :
    b ∈ singletons μ ↔ blockSet μ (blk μ b) = {b} := by
  simp [singletons]

lemma singleton_rel (μ : Setoid (Fin n)) (b : Fin n) (hb : b ∈ singletons μ) (y : Fin n) :
    μ y b ↔ y = b := by
  rw [mem_singletons] at hb
  have : y ∈ blockSet μ (blk μ b) ↔ y ∈ ({b} : Finset (Fin n)) := by rw [hb]
  simp only [blockSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
    blk, Quotient.eq] at this
  exact this

lemma card_singletons (μ : Setoid (Fin n)) : (singletons μ).card = numBlocksOfSize μ 1 := by
  unfold numBlocksOfSize
  refine Finset.card_bij (fun b _ => blk μ b) ?_ ?_ ?_
  · intro b hb
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    unfold blockSize
    rw [(mem_singletons μ b).mp hb, Finset.card_singleton]
  · intro b hb b' hb' h
    exact ((singleton_rel μ b hb b').mp (Quotient.eq.mp h.symm)).symm
  · intro B hB
    have hB2 : (blockSet μ B).card = 1 := (Finset.mem_filter.mp hB).2
    obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hB2
    have hbB : b ∈ blockSet μ B := by rw [hb]; exact Finset.mem_singleton_self b
    have hbB2 : blk μ b = B := (Finset.mem_filter.mp hbB).2
    refine ⟨b, ?_, hbB2⟩
    rw [mem_singletons, hbB2, hb]

lemma blockSet_perm (π : Equiv.Perm (Fin n)) (μ : Setoid (Fin n)) (j : Fin n) :
    blockSet (permPart π μ) (blk (permPart π μ) (π j)) = (blockSet μ (blk μ j)).map π.toEmbedding := by
  ext y
  simp only [Finset.mem_map, Equiv.coe_toEmbedding, blockSet, Finset.mem_filter,
    Finset.mem_univ, true_and, blk, Quotient.eq]
  unfold permPart
  rw [Setoid.comap_rel, Equiv.symm_apply_apply]
  constructor
  · intro hy
    exact ⟨π.symm y, hy, Equiv.apply_symm_apply _ _⟩
  · rintro ⟨x, hx, rfl⟩
    rw [Equiv.symm_apply_apply]
    exact hx

lemma mem_singletons_perm (π : Equiv.Perm (Fin n)) (μ : Setoid (Fin n)) (b : Fin n)
    (hb : b ∈ singletons μ) : π b ∈ singletons (permPart π μ) := by
  rw [mem_singletons, blockSet_perm, (mem_singletons μ b).mp hb]
  simp

lemma singletons_perm (π : Equiv.Perm (Fin n)) (μ : Setoid (Fin n)) :
    singletons (permPart π μ) = (singletons μ).map π.toEmbedding := by
  ext y
  simp only [Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · intro hy
    refine ⟨π.symm y, ?_, Equiv.apply_symm_apply _ _⟩
    have h := blockSet_perm π μ (π.symm y)
    rw [Equiv.apply_symm_apply, (mem_singletons _ y).mp hy] at h
    rw [mem_singletons]
    have h2 : (blockSet μ (blk μ (π.symm y))).map π.toEmbedding = ({π.symm y} : Finset (Fin n)).map
        π.toEmbedding := by
      rw [← h]
      simp
    exact Finset.map_injective _ h2
  · rintro ⟨x, hx, rfl⟩
    exact mem_singletons_perm π μ x hx

lemma permPart_mul (π τ : Equiv.Perm (Fin n)) (μ : Setoid (Fin n)) :
    permPart (π * τ) μ = permPart π (permPart τ μ) := by
  unfold permPart
  ext x y
  simp only [Setoid.comap_rel, Equiv.Perm.mul_def, Equiv.symm_trans_apply]

lemma permPart_swap_singletons (μ : Setoid (Fin n)) (b c : Fin n) (hb : b ∈ singletons μ)
    (hc : c ∈ singletons μ) : permPart (Equiv.swap b c) μ = μ := by
  unfold permPart
  ext x y
  simp only [Setoid.comap_rel, Equiv.symm_swap]
  have hbr := singleton_rel μ b hb
  have hcr := singleton_rel μ c hc
  -- relations with the two singletons
  have key : ∀ x y : Fin n, μ x y → μ (Equiv.swap b c x) (Equiv.swap b c y) := by
    intro x y hxy
    by_cases hxb : x = b
    · subst hxb
      have hy : y = x := (hbr y).mp (μ.symm hxy)
      subst hy
      exact μ.refl _
    by_cases hxc : x = c
    · subst hxc
      have hy : y = x := (hcr y).mp (μ.symm hxy)
      subst hy
      exact μ.refl _
    have hyb : y ≠ b := fun h => hxb ((hbr x).mp (h ▸ hxy))
    have hyc : y ≠ c := fun h => hxc ((hcr x).mp (h ▸ hxy))
    rw [Equiv.swap_apply_of_ne_of_ne hxb hxc, Equiv.swap_apply_of_ne_of_ne hyb hyc]
    exact hxy
  constructor
  · intro h
    have := key _ _ h
    simpa only [Equiv.swap_apply_self] using this
  · exact key x y

lemma mem_orbit {μ ν : Setoid (Fin n)} : ν ∈ orbit μ ↔ ∃ π : Equiv.Perm (Fin n), permPart π μ = ν := by
  simp [orbit]

/-- The fibre of the unhighlighting map over `ν`. -/
lemma fibre_eq (μo : Setoid (Fin n)) (a : Fin n) (ha : a ∈ singletons μo) (ν : Setoid (Fin n))
    (hν : ν ∈ orbit μo) :
    (horbit (μo, {a})).filter (fun x => x.1 = ν) = (singletons ν).image (fun b => (ν, {b})) := by
  obtain ⟨π, rfl⟩ := mem_orbit.mp hν
  ext x
  simp only [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨hx, hx1⟩
    obtain ⟨σ, rfl⟩ := mem_horbit.mp hx
    simp only [permHPart] at hx1 ⊢
    refine ⟨σ a, ?_, ?_⟩
    · rw [← hx1]
      exact mem_singletons_perm σ μo a ha
    · simp [hx1]
  · rintro ⟨b, hb, rfl⟩
    refine ⟨?_, rfl⟩
    rw [mem_horbit]
    refine ⟨Equiv.swap b (π a) * π, ?_⟩
    simp only [permHPart, permPart_mul, Finset.map_singleton, Equiv.coe_toEmbedding,
      Equiv.Perm.mul_apply, Equiv.swap_apply_right]
    rw [permPart_swap_singletons _ b (π a) hb (mem_singletons_perm π μo a ha)]

lemma card_horbit (μo : Setoid (Fin n)) (a : Fin n) (ha : a ∈ singletons μo) :
    (horbit (μo, {a})).card = (singletons μo).card * (orbit μo).card := by
  have hmaps : ∀ x ∈ horbit (μo, {a}), x.1 ∈ orbit μo := by
    intro x hx
    obtain ⟨σ, rfl⟩ := mem_horbit.mp hx
    exact mem_orbit.mpr ⟨σ, rfl⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  rw [Finset.sum_congr rfl (fun ν hν => by rw [fibre_eq μo a ha ν hν])]
  have : ∀ ν ∈ orbit μo, ((singletons ν).image (fun b => (ν, ({b} : Finset (Fin n))))).card =
      (singletons μo).card := by
    intro ν hν
    rw [Finset.card_image_of_injective _ (fun b b' h => by simpa using h)]
    obtain ⟨π, rfl⟩ := mem_orbit.mp hν
    rw [singletons_perm, Finset.card_map]
  rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_comm]


/-! ### Coefficients and the per-partition bound -/

lemma coef_vanish (t : ℕ) (φ : EuclideanSpace ℂ (Inp n q)) (hφ : φ ∈ Xle n q t) (σ' : Inp n q)
    (hσ' : t < (supp σ').card) : ∑ y, star (KDistinctLB.fourier σ' y) * φ y = 0 := by
  induction hφ using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨σ, hσ, rfl⟩ := hv
    have hne : σ' ≠ σ := by
      intro h
      rw [h] at hσ'
      omega
    have hterm : ∀ y, star (KDistinctLB.fourier σ' y) * KDistinctLB.fourier σ y =
        star ((Real.sqrt ((q : ℝ) ^ n) : ℂ))⁻¹ * ((Real.sqrt ((q : ℝ) ^ n) : ℂ))⁻¹ *
          (star (zeta q (∑ k, σ' k * y k)) * zeta q (∑ k, σ k * y k)) := by
      intro y
      simp only [KDistinctLB.fourier, PiLp.toLp_apply, star_mul']
      ring
    simp only [hterm, ← Finset.mul_sum, char_orth, if_neg hne, mul_zero]
  | zero => simp
  | add x y _ _ hx hy =>
    simp only [WithLp.ofLp_add, Pi.add_apply, mul_add, Finset.sum_add_distrib, hx, hy, add_zero]
  | smul c x _ hx =>
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    have : ∑ y, star (KDistinctLB.fourier σ' y) * (c * x y) =
        c * ∑ y, star (KDistinctLB.fourier σ' y) * x y := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      ring
    rw [this, hx, mul_zero]

lemma SsetL_singleton (ν : Setoid (Fin n)) (b : Fin n) (hb : b ∈ singletons ν)
    (τ : Quotient ν → ZMod q) :
    SsetL ν (hlL (ν, {b})) τ = if τ (blk ν b) ≠ 0 then Sset ν τ else ∅ := by
  ext σ
  simp only [SsetL, Sset, hlL]
  have hval : ∀ σ : Inp n q, tauOf ν σ (blk ν b) = σ b := by
    intro σ
    simp only [tauOf, (mem_singletons ν b).mp hb, Finset.sum_singleton]
  by_cases hτ : τ (blk ν b) ≠ 0
  · rw [if_pos hτ]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq,
      Finset.singleton_subset_iff]
    constructor
    · exact fun h => h.1
    · intro h
      refine ⟨h, ?_⟩
      simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← hval σ, h]
      exact hτ
  · rw [if_neg hτ]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq,
      Finset.singleton_subset_iff, Finset.notMem_empty, iff_false, not_and]
    intro h hmem
    simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    apply hτ
    rw [← h, hval σ]
    exact hmem

lemma per_nu_bound (t : ℕ) (α : Inp n q → ℂ) (hα : ∀ σ, t < (supp σ).card → α σ = 0)
    (ν : Setoid (Fin n)) :
    ∑ b ∈ singletons ν, ∑ τ : Quotient ν → ZMod q,
        ‖∑ σ ∈ SsetL ν (hlL (ν, {b})) τ, α σ‖ ^ 2 ≤
      t * ∑ τ : Quotient ν → ZMod q, ‖∑ σ ∈ Sset ν τ, α σ‖ ^ 2 := by
  have h1 : ∀ b ∈ singletons ν, ∑ τ : Quotient ν → ZMod q,
      ‖∑ σ ∈ SsetL ν (hlL (ν, {b})) τ, α σ‖ ^ 2 =
      ∑ τ : Quotient ν → ZMod q, if τ (blk ν b) ≠ 0 then ‖∑ σ ∈ Sset ν τ, α σ‖ ^ 2 else 0 := by
    intro b hb
    refine Finset.sum_congr rfl (fun τ _ => ?_)
    rw [SsetL_singleton ν b hb τ]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum (fun τ _ => ?_)
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  by_cases hβ : ∑ σ ∈ Sset ν τ, α σ = 0
  · rw [hβ, norm_zero]
    simp
  · obtain ⟨σ, hσ, hασ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hβ
    have hσt : (supp σ).card ≤ t := by
      by_contra h
      exact hασ (hα σ (by omega))
    have hτσ : tauOf ν σ = τ := (Finset.mem_filter.mp hσ).2
    have hsupp : (suppB ν τ).card ≤ t := by
      rw [← hτσ]
      exact (card_suppB_le ν σ).trans hσt
    have hcard : ((singletons ν).filter (fun b => τ (blk ν b) ≠ 0)).card ≤ (suppB ν τ).card := by
      refine Finset.card_le_card_of_injOn (fun b => blk ν b) ?_ ?_
      · intro b hb
        simp only [Finset.coe_filter, Set.mem_setOf_eq] at hb
        simp only [suppB, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
        exact hb.2
      · intro b hb b' hb' h
        simp only [Finset.coe_filter, Set.mem_setOf_eq] at hb hb'
        exact ((singleton_rel ν b hb.1 b').mp (Quotient.eq.mp h.symm)).symm
    have : (((singletons ν).filter (fun b => τ (blk ν b) ≠ 0)).card : ℝ) ≤ t := by
      exact_mod_cast hcard.trans hsupp
    exact mul_le_mul_of_nonneg_right this (sq_nonneg _)

end KD68

open KD68 in
/-- **Lemma 6.8** (arXiv:2604.05133v2, p. 37). -/
theorem solution {n q : ℕ} [NeZero q] (μo : Setoid (Fin n)) (a : Fin n)
    (ha : blockSet μo (blk μo a) = {a}) (t : ℕ) (φ : EuclideanSpace ℂ (Inp n q))
    (hφ : φ ∈ Xle n q t) :
    (numBlocksOfSize μo 1 : ℝ) *
        ‖app ((hlUniform (q := q) (horbit (μo, {a}))).knowOp (hlKS (horbit (μo, {a})))) φ‖ ^ 2 ≤
      t * ‖app (plainUniform (q := q) (orbit μo)).Ups φ‖ ^ 2 := by
  have ha' : a ∈ singletons μo := (mem_singletons μo a).mpr ha
  set α : Inp n q → ℂ := fun σ => ∑ y, star (KDistinctLB.fourier σ y) * φ y with hαdef
  have hα : ∀ σ, t < (supp σ).card → α σ = 0 := fun σ hσ => coef_vanish t φ hφ σ hσ
  have hφe : φ = ∑ σ, α σ • KDistinctLB.fourier σ := fourier_expand φ
  have hmemb : (μo, ({a} : Finset (Fin n))) ∈ horbit (μo, {a}) :=
    mem_horbit.mpr ⟨1, permHPart_one _⟩
  have hmemo : μo ∈ orbit μo := mem_orbit.mpr ⟨1, (congrArg Prod.fst (permHPart_one (μo, ∅)))⟩
  have hcb : (0 : ℝ) < (horbit (μo, ({a} : Finset (Fin n)))).card := by
    exact_mod_cast Finset.card_pos.mpr ⟨_, hmemb⟩
  have hco : (0 : ℝ) < (orbit μo).card := by exact_mod_cast Finset.card_pos.mpr ⟨_, hmemo⟩
  rw [norm_knowOp_sq _ (prob_hlUniform_nonneg _),
    norm_Ups_sq _ (prob_plainUniform_nonneg _) (fun μ => by
      rw [typeProb_plainUniform]
      exact one_div_pos.mpr hco)]
  simp only [typeProb_hlUniform, typeProb_plainUniform]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  have hF : ∀ μ : horbit (μo, ({a} : Finset (Fin n))),
      ‖app ((hlUniform (q := q) (horbit (μo, {a}))).knowOpT (hlKS (horbit (μo, {a}))) μ) φ‖ ^ 2 =
        ∑ τ : Quotient μ.1.1 → ZMod q, ‖∑ σ ∈ SsetL μ.1.1 (hlL μ.1) τ, α σ‖ ^ 2 := by
    intro μ
    rw [hφe]
    rw [show hlUniform (q := q) (horbit (μo, ({a} : Finset (Fin n)))) = relaxedProblem (q := q)
        (fun μ : horbit (μo, ({a} : Finset (Fin n))) => μ.1.1)
        (fun _ => 1 / ((horbit (μo, ({a} : Finset (Fin n)))).card : ℝ))
        (fun μ ρ => μ.1.2 = ρ) from rfl]
    rw [norm_knowOpT (q := q) _ _ _ μ (one_div_pos.mpr hcb)]
    rfl
  have hG : ∀ ν : orbit μo, ‖app ((plainUniform (q := q) (orbit μo)).UpsT ν) φ‖ ^ 2 =
      ∑ τ : Quotient ν.1 → ZMod q, ‖∑ σ ∈ Sset ν.1 τ, α σ‖ ^ 2 := by
    intro ν
    rw [hφe]
    rw [show plainUniform (q := q) (orbit μo) = relaxedProblem (q := q)
        (fun μ : orbit μo => id μ.1) (fun _ => 1 / ((orbit μo).card : ℝ))
        (fun μ ρ => (fun (_ : Setoid (Fin n)) (_ : Finset (Fin n)) => False) μ.1 ρ) from rfl]
    rw [norm_UpsT (q := q) _ _ _ ν (one_div_pos.mpr hco)]
    rfl
  simp only [hF, hG]
  set F : HPart n → ℝ := fun x => ∑ τ : Quotient x.1 → ZMod q,
    ‖∑ σ ∈ SsetL x.1 (hlL x) τ, α σ‖ ^ 2 with hFdef
  set G : Setoid (Fin n) → ℝ := fun ν => ∑ τ : Quotient ν → ZMod q,
    ‖∑ σ ∈ Sset ν τ, α σ‖ ^ 2 with hGdef
  have hFsum : ∑ μ : horbit (μo, ({a} : Finset (Fin n))),
      ∑ τ : Quotient μ.1.1 → ZMod q, ‖∑ σ ∈ SsetL μ.1.1 (hlL μ.1) τ, α σ‖ ^ 2 =
      ∑ x ∈ horbit (μo, ({a} : Finset (Fin n))), F x :=
    Finset.sum_coe_sort (horbit (μo, ({a} : Finset (Fin n)))) F
  have hGsum : ∑ ν : orbit μo, ∑ τ : Quotient ν.1 → ZMod q, ‖∑ σ ∈ Sset ν.1 τ, α σ‖ ^ 2 =
      ∑ ν ∈ orbit μo, G ν := Finset.sum_coe_sort (orbit μo) G
  rw [hFsum, hGsum]
  have hmaps : ∀ x ∈ horbit (μo, ({a} : Finset (Fin n))), x.1 ∈ orbit μo := by
    intro x hx
    obtain ⟨σ, rfl⟩ := mem_horbit.mp hx
    exact mem_orbit.mpr ⟨σ, rfl⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfib : ∀ ν ∈ orbit μo,
      ∑ x ∈ (horbit (μo, ({a} : Finset (Fin n)))).filter (fun x => x.1 = ν), F x =
        ∑ b ∈ singletons ν, F (ν, {b}) := by
    intro ν hν
    rw [fibre_eq μo a ha' ν hν, Finset.sum_image (fun b _ b' _ h => by simpa using h)]
  rw [Finset.sum_congr rfl hfib]
  have hle : ∑ ν ∈ orbit μo, ∑ b ∈ singletons ν, F (ν, {b}) ≤ t * ∑ ν ∈ orbit μo, G ν := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun ν _ => per_nu_bound t α hα ν)
  have hcard := card_horbit μo a ha'
  rw [card_singletons] at hcard
  have hs : (0 : ℝ) < numBlocksOfSize μo 1 := by
    rw [← card_singletons]
    exact_mod_cast Finset.card_pos.mpr ⟨a, ha'⟩
  rw [hcard]
  push_cast
  generalize (∑ ν ∈ orbit μo, ∑ b ∈ singletons ν, F (ν, {b})) = X at hle ⊢
  generalize (∑ ν ∈ orbit μo, G ν) = Y at hle ⊢
  generalize (numBlocksOfSize μo 1 : ℝ) = S at hs ⊢
  generalize ((orbit μo).card : ℝ) = Mo at hco ⊢
  have h1 : S * (1 / (S * Mo) * X) = 1 / Mo * X := by
    field_simp
  rw [h1]
  calc 1 / Mo * X ≤ 1 / Mo * (t * Y) := mul_le_mul_of_nonneg_left hle (one_div_pos.mpr hco).le
    _ = t * (1 / Mo * Y) := by ring
