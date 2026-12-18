-- Prove2me | solution 1 for KDistinctLB.lemma_6_14
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T07:53:45.970484+00:00
-- url     : https://prove2.me/submissions/b19b266e-37aa-4f15-981b-27999cf94a48

import Mathlib
import Definitions.hex_66.hex_c4.Def_KDistinctLB_QueryModel
import Definitions.hex_4e.hex_f5.Def_KDistinctLB_HiddenProblem
import Definitions.hex_84.hex_09.Def_KDistinctLB_Knowledge
import Definitions.hex_98.hex_ca.Def_KDistinctLB_Partitions
import Definitions.hex_31.hex_02.Def_KDistinctLB_Highlighted
import Theorems.hex_ee.hex_20.Thm_KDistinctLB_claim_4_6
import Theorems.hex_93.hex_e7.Thm_KDistinctLB_claim_6_5
import Theorems.hex_0a.hex_fd.Thm_KDistinctLB_eq_3_30

open Classical

universe u v w

open KDistinctLB

namespace KD614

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

section Split

variable {n : ℕ} (μ : Setoid (Fin n)) (i : Fin n)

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


end Split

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

lemma mem_orbit {μ ν : Setoid (Fin n)} : ν ∈ orbit μ ↔ ∃ π : Equiv.Perm (Fin n), permPart π μ = ν := by
  simp [orbit]

lemma hier_facts (k : ℕ) (h : HPart n) (hhl : IsHighlighted h) (hk : h.2.card = k) :
    ∀ j, j ≤ k - 1 →
      IsHighlighted (splitMax^[j] h) ∧ (splitMax^[j] h).2.card = k - j ∧
      (splitMax^[j] h).2 ⊆ h.2 ∧
      ∀ x, x ∉ h.2 → blockSet (splitMax^[j] h).1 (blk (splitMax^[j] h).1 x) =
        blockSet h.1 (blk h.1 x) := by
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨hhl, ?_, subset_refl _, fun x _ => rfl⟩
    simpa using hk
  | succ j ih =>
    intro hj
    obtain ⟨h1, h2, h3, h4⟩ := ih (by omega)
    set H := splitMax^[j] h with hH
    have hne : H.2.Nonempty := Finset.card_pos.mp (by omega)
    set m := H.2.max' hne with hmdef
    have hm : m ∈ H.2 := Finset.max'_mem _ _
    have hsplit : splitMax^[j + 1] h = splitOff H m := by
      rw [Function.iterate_succ_apply', ← hH, splitMax, dif_pos hne]
    rw [hsplit]
    refine ⟨?_, ?_, ?_, ?_⟩
    · obtain ⟨j0, hj0, hne0⟩ := Finset.exists_mem_ne (by omega : 1 < H.2.card) m
      refine ⟨blk (splitSetoid H.1 m) j0, ?_⟩
      show H.2.erase m = blockSet (splitSetoid H.1 m) (blk (splitSetoid H.1 m) j0)
      rw [blockSet_split_ne H.1 m j0 hne0]
      congr 1
      obtain ⟨b, hb⟩ := h1
      rw [hb] at hj0 ⊢
      have : blk H.1 j0 = b := (Finset.mem_filter.mp hj0).2
      rw [this]
    · show (H.2.erase m).card = k - (j + 1)
      rw [Finset.card_erase_of_mem hm]
      omega
    · exact (Finset.erase_subset m H.2).trans h3
    · intro x hx
      have hxm : x ≠ m := fun hxm => hx (h3 (hxm ▸ hm))
      show blockSet (splitSetoid H.1 m) (blk (splitSetoid H.1 m) x) = _
      rw [blockSet_split_ne H.1 m x hxm, h4 x hx]
      apply Finset.erase_eq_of_notMem
      intro hmx
      apply hx
      obtain ⟨b, hb⟩ := hhl
      have hmh : m ∈ h.2 := h3 hm
      rw [hb] at hmh ⊢
      have e1 : blk h.1 m = b := (Finset.mem_filter.mp hmh).2
      have e2 : blk h.1 m = blk h.1 x := (Finset.mem_filter.mp hmx).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e2 ▸ e1⟩

lemma typeProb_relaxedUniform {Ty R : Type*} (Mc : Finset Ty) (part : Ty → Setoid (Fin n))
    (correct : Ty → R → Prop) (μ : Mc) :
    (relaxedUniform (q := q) Mc part correct).typeProb μ = 1 / (Mc.card : ℝ) := by
  have hq : (0 : ℝ) < q := by
    have := NeZero.ne q
    exact_mod_cast Nat.pos_of_ne_zero this
  simp only [HiddenProblem.typeProb, relaxedUniform, relaxedProblem]
  rw [Fintype.sum_sigma, Finset.sum_eq_single μ]
  · simp only [if_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [Fintype.card_fun, ZMod.card]
    have hqn : (0 : ℝ) < (q : ℝ) ^ numBlocks (part μ.1) := pow_pos hq _
    unfold numBlocks at hqn ⊢
    push_cast
    field_simp
  · intro b _ hb
    simp [hb]
  · simp

lemma relaxedUniform_dist {Ty R : Type*} (Mc : Finset Ty) (part : Ty → Setoid (Fin n))
    (correct : Ty → R → Prop) (hMc : Mc.Nonempty) :
    (relaxedUniform (q := q) Mc part correct).IsDistribution ∧
      ∀ μ, 0 < (relaxedUniform (q := q) Mc part correct).typeProb μ := by
  have hc : (0 : ℝ) < Mc.card := by exact_mod_cast hMc.card_pos
  refine ⟨⟨fun j => ?_, ?_⟩, fun μ => by
    rw [typeProb_relaxedUniform]
    exact one_div_pos.mpr hc⟩
  · simp only [relaxedUniform, relaxedProblem]
    positivity
  · have hsum : ∑ j, (relaxedUniform (q := q) Mc part correct).prob j =
        ∑ μ, (relaxedUniform (q := q) Mc part correct).typeProb μ := by
      simp only [HiddenProblem.typeProb]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Finset.sum_eq_single ((relaxedUniform (q := q) Mc part correct).typ j)]
      · rw [if_pos rfl]
      · intro b _ hb
        rw [if_neg (Ne.symm hb)]
      · simp
    rw [hsum]
    simp only [typeProb_relaxedUniform, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
      nsmul_eq_mul]
    field_simp

noncomputable def retarget {W R : Type*} [Fintype W] [DecidableEq W] [Fintype R]
    (A : QueryAlg n q W R) : QueryAlg n q W (Finset (Fin n)) where
  init := A.init
  init_norm := A.init_norm
  U := A.U
  meas := fun ρ => if ρ = ∅ then 1 else 0
  meas_orth := by
    refine ⟨fun ρ => ?_, fun ρ => ?_, fun ρ ρ' hρ => ?_, ?_⟩
    · dsimp only
      split_ifs
      · exact Matrix.isHermitian_one
      · exact Matrix.isHermitian_zero
    · dsimp only
      split_ifs <;> simp
    · by_cases h1 : ρ = ∅
      · have h2 : ρ' ≠ ∅ := fun h2 => hρ (h1.trans h2.symm)
        simp [h1, h2]
      · simp [h1]
    · rw [Finset.sum_ite_eq']
      simp

lemma retarget_psi {W R : Type*} [Fintype W] [DecidableEq W] [Fintype R]
    (A : QueryAlg n q W R) (t : ℕ) : (retarget A).psi t = A.psi t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    show app combOracleX (app (onA ((retarget A).U t : Matrix _ _ ℂ)) ((retarget A).psi t)) =
      app combOracleX (app (onA (A.U t : Matrix _ _ ℂ)) (A.psi t))
    rw [ih]
    rfl

lemma retarget_psi' {W R : Type*} [Fintype W] [DecidableEq W] [Fintype R]
    (A : QueryAlg n q W R) (t : ℕ) : (retarget A).psi' t = A.psi' t := by
  show app (onA ((retarget A).U t : Matrix _ _ ℂ)) ((retarget A).psi t) =
    app (onA (A.U t : Matrix _ _ ℂ)) (A.psi t)
  rw [retarget_psi]
  rfl


/-! ### Norms of the operators of uniform relaxed problems -/

section Norms

variable {M R : Type*} [Fintype M] [Fintype R] (part : M → Setoid (Fin n)) (cM : ℝ)
  (correct : M → R → Prop)

lemma typeProb_const (μ : M) :
    (relaxedProblem (q := q) part (fun _ => cM) correct).typeProb μ = cM := by
  have hq : (0 : ℝ) < q := by
    have := NeZero.ne q
    exact_mod_cast Nat.pos_of_ne_zero this
  simp only [HiddenProblem.typeProb, relaxedProblem]
  rw [Fintype.sum_sigma, Finset.sum_eq_single μ]
  · simp only [if_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [Fintype.card_fun, ZMod.card]
    have hqn : (0 : ℝ) < (q : ℝ) ^ numBlocks (part μ) := pow_pos hq _
    unfold numBlocks at hqn ⊢
    push_cast
    field_simp
  · intro b _ hb
    simp [hb]
  · simp

lemma norm_coef_sq (cM : ℝ) (hcM : 0 < cM) (μ : M) (β : (Quotient (part μ) → ZMod q) → ℂ) :
    ∑ z : Quotient (part μ) → ZMod q, ‖((Real.sqrt cM : ℝ) : ℂ) *
        ((((Real.sqrt ((q : ℝ) ^ numBlocks (part μ)))⁻¹ : ℝ) : ℂ) *
          ∑ τ, β τ * zeta q (∑ b, τ b * z b))‖ ^ 2 = cM * ∑ τ, ‖β τ‖ ^ 2 := by
  have hq : (0 : ℝ) < q := by
    have := NeZero.ne q
    exact_mod_cast Nat.pos_of_ne_zero this
  simp only [norm_mul, mul_pow]
  rw [← Finset.mul_sum, ← Finset.mul_sum, plancherel β]
  have hc : ‖((Real.sqrt cM : ℝ) : ℂ)‖ ^ 2 = cM := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt hcM.le]
  have hs : ‖(((Real.sqrt ((q : ℝ) ^ numBlocks (part μ)))⁻¹ : ℝ) : ℂ)‖ ^ 2 *
      (q : ℝ) ^ Fintype.card (Quotient (part μ)) = 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
      inv_pow, Real.sq_sqrt (pow_nonneg hq.le _)]
    unfold numBlocks
    have : (0 : ℝ) < (q : ℝ) ^ Fintype.card (Quotient (part μ)) := pow_pos hq _
    field_simp
  rw [hc, ← mul_assoc (‖(((Real.sqrt ((q : ℝ) ^ numBlocks (part μ)))⁻¹ : ℝ) : ℂ)‖ ^ 2), hs,
    one_mul]

lemma coord_knowOp (hcM : 0 < cM) (L : M → Set (Finset (Fin n))) (α : Inp n q → ℂ) (μ : M)
    (z : Quotient (part μ) → ZMod q) :
    app ((relaxedProblem (q := q) part (fun _ => cM) correct).knowOp L) (∑ σ, α σ • fourier σ)
        ⟨μ, z⟩ =
      ((Real.sqrt cM : ℝ) : ℂ) * ((((Real.sqrt ((q : ℝ) ^ numBlocks (part μ)))⁻¹ : ℝ) : ℂ) *
        ∑ τ, (∑ σ ∈ SsetL (part μ) (L μ) τ, α σ) * zeta q (∑ b, τ b * z b)) := by
  have h46 := fun μ' : M => (claim_4_6 (q := q) part (fun _ => cM) correct μ' hcM α L).2
  unfold HiddenProblem.knowOp
  rw [app_sum_smul_mat]
  simp only [typeProb_const]
  have h46' : ∀ μ' : M, app ((relaxedProblem (q := q) part (fun _ => cM) correct).knowOpT L μ')
      (∑ σ, α σ • fourier σ) = _ := h46
  simp only [h46']
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single μ]
  · congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun τ _ => ?_)
    rw [RF_apply_same]
    ring
  · intro μ' _ hμ'
    rw [Finset.sum_eq_zero (fun τ _ => by
      rw [RF_apply_ne part μ' μ (Ne.symm hμ'), mul_zero]), mul_zero]
  · simp

lemma block_knowOp (hcM : 0 < cM) (L : M → Set (Finset (Fin n))) (α : Inp n q → ℂ) (μ : M) :
    ∑ z : Quotient (part μ) → ZMod q,
      ‖app ((relaxedProblem (q := q) part (fun _ => cM) correct).knowOp L)
        (∑ σ, α σ • fourier σ) ⟨μ, z⟩‖ ^ 2 =
      cM * ∑ τ, ‖∑ σ ∈ SsetL (part μ) (L μ) τ, α σ‖ ^ 2 := by
  simp only [coord_knowOp part cM correct hcM]
  exact norm_coef_sq part cM hcM μ (fun τ => ∑ σ ∈ SsetL (part μ) (L μ) τ, α σ)

lemma Ups_eq_sum {M I R : Type*} [Fintype M] [Fintype I] [Fintype R]
    (P : HiddenProblem n q M I R) (hpos : ∀ μ, 0 < P.typeProb μ) :
    P.Ups = ∑ μ, ((Real.sqrt (P.typeProb μ) : ℝ) : ℂ) • P.UpsT μ := by
  ext j x
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, HiddenProblem.Ups,
    HiddenProblem.UpsT]
  rw [Finset.sum_eq_single (P.typ j)]
  · by_cases hx : P.str j = x
    · simp only [hx, and_self, if_true]
      rw [← Complex.ofReal_mul, ← Real.sqrt_mul (hpos _).le, mul_div_cancel₀ _ (hpos _).ne']
    · simp [hx]
  · intro μ _ hμ
    have : ¬ (P.typ j = μ ∧ P.str j = x) := fun h => hμ h.1.symm
    rw [if_neg this, mul_zero]
  · simp

lemma coord_Ups (hcM : 0 < cM) (α : Inp n q → ℂ) (μ : M) (z : Quotient (part μ) → ZMod q) :
    app (relaxedProblem (q := q) part (fun _ => cM) correct).Ups (∑ σ, α σ • fourier σ) ⟨μ, z⟩ =
      ((Real.sqrt cM : ℝ) : ℂ) * ((((Real.sqrt ((q : ℝ) ^ numBlocks (part μ)))⁻¹ : ℝ) : ℂ) *
        ∑ τ, (∑ σ ∈ Sset (part μ) τ, α σ) * zeta q (∑ b, τ b * z b)) := by
  have h46 := fun μ' : M => (claim_4_6 (q := q) part (fun _ => cM) correct μ' hcM α
    (fun _ => ∅)).1
  rw [Ups_eq_sum _ (fun μ' => by rw [typeProb_const]; exact hcM), app_sum_smul_mat]
  simp only [typeProb_const]
  have h46' : ∀ μ' : M, app ((relaxedProblem (q := q) part (fun _ => cM) correct).UpsT μ')
      (∑ σ, α σ • fourier σ) = _ := h46
  simp only [h46']
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single μ]
  · congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun τ _ => ?_)
    rw [RF_apply_same]
    ring
  · intro μ' _ hμ'
    rw [Finset.sum_eq_zero (fun τ _ => by
      rw [RF_apply_ne part μ' μ (Ne.symm hμ'), mul_zero]), mul_zero]
  · simp

lemma block_Ups (hcM : 0 < cM) (α : Inp n q → ℂ) (μ : M) :
    ∑ z : Quotient (part μ) → ZMod q,
      ‖app (relaxedProblem (q := q) part (fun _ => cM) correct).Ups
        (∑ σ, α σ • fourier σ) ⟨μ, z⟩‖ ^ 2 =
      cM * ∑ τ, ‖∑ σ ∈ Sset (part μ) τ, α σ‖ ^ 2 := by
  simp only [coord_Ups part cM correct hcM]
  exact norm_coef_sq part cM hcM μ (fun τ => ∑ σ ∈ Sset (part μ) τ, α σ)

end Norms

/-! ### Slices -/

lemma liftA_apply {ι κ : Type*} [Fintype ι] (K : Matrix κ ι ℂ) {W : Type*} [Fintype W]
    [DecidableEq W] (ψ : EuclideanSpace ℂ (ι × Reg n q W)) (j : κ) (a : Reg n q W) :
    app (liftA K) ψ (j, a) = app K (WithLp.toLp 2 (fun x => ψ (x, a))) j := by
  rw [app_apply, app_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.sum_eq_single a]
  · simp [liftA, Matrix.kroneckerMap_apply, Matrix.one_apply]
  · intro a' _ ha'
    simp [liftA, Matrix.kroneckerMap_apply, Matrix.one_apply, Ne.symm ha']
  · simp

lemma norm_Xi_sq (Mc : Finset (HPart n)) {W : Type*} [Fintype W] [DecidableEq W]
    (K : Matrix (RelaxedIdx (fun μ : Mc => μ.1.1) q) (Inp n q) ℂ)
    (ψ : EuclideanSpace ℂ (Inp n q × Reg n q W)) :
    ‖app (Xi (q := q) Mc W) (app (liftA K) ψ)‖ ^ 2 =
      ∑ a : Reg n q W, ∑ μ : Mc, if a.1.1 ∈ μ.1.2 then
        ∑ z : Quotient μ.1.1 → ZMod q,
          ‖app K (WithLp.toLp 2 (fun x => ψ (x, a))) ⟨μ, z⟩‖ ^ 2 else 0 := by
  rw [norm_sq_eq, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl (fun μ _ => ?_)
  have hX : ∀ z : Quotient μ.1.1 → ZMod q,
      app (Xi (q := q) Mc W) (app (liftA K) ψ) (⟨μ, z⟩, a) =
        (if a.1.1 ∈ μ.1.2 then 1 else 0) *
          app K (WithLp.toLp 2 (fun x => ψ (x, a))) ⟨μ, z⟩ := by
    intro z
    unfold Xi
    rw [app_diag' _, liftA_apply]
  simp only [hX]
  split_ifs with hi
  · simp
  · simp

lemma norm_liftA_sq' {ι κ : Type*} [Fintype ι] [Fintype κ] (K : Matrix κ ι ℂ) {W : Type*}
    [Fintype W] [DecidableEq W] (ψ : EuclideanSpace ℂ (ι × Reg n q W)) :
    ‖app (liftA K) ψ‖ ^ 2 = ∑ a : Reg n q W, ‖app K (WithLp.toLp 2 (fun x => ψ (x, a)))‖ ^ 2 := by
  rw [norm_sq_eq, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [norm_sq_eq]
  simp only [liftA_apply]

/-! ### Splitting a block into a part and singletons -/

/-- The partition obtained from `P` by splitting the block `B` into `C ∩ B` and singletons. -/
def splitS (P : Setoid (Fin n)) (B C : Finset (Fin n)) : Setoid (Fin n) where
  r x y := (x ∈ C ∩ B ∧ y ∈ C ∩ B) ∨ x = y ∨ (x ∉ B ∧ y ∉ B ∧ P x y)
  iseqv := by
    refine ⟨fun x => Or.inr (Or.inl rfl), ?_, ?_⟩
    · intro x y hxy
      rcases hxy with ⟨h1, h2⟩ | h | ⟨h1, h2, h3⟩
      · exact Or.inl ⟨h2, h1⟩
      · exact Or.inr (Or.inl h.symm)
      · exact Or.inr (Or.inr ⟨h2, h1, Setoid.symm' P h3⟩)
    · intro x y z hxy hyz
      rcases hxy with ⟨h1, h2⟩ | h | ⟨h1, h2, h3⟩
      · rcases hyz with ⟨h4, h5⟩ | h | ⟨h4, h5, h6⟩
        · exact Or.inl ⟨h1, h5⟩
        · subst h
          exact Or.inl ⟨h1, h2⟩
        · exact absurd (Finset.mem_inter.mp h2).2 h4
      · subst h
        exact hyz
      · rcases hyz with ⟨h4, h5⟩ | h | ⟨h4, h5, h6⟩
        · exact absurd (Finset.mem_inter.mp h4).2 h2
        · subst h
          exact Or.inr (Or.inr ⟨h1, h2, h3⟩)
        · exact Or.inr (Or.inr ⟨h1, h5, Setoid.trans' P h3 h6⟩)

lemma splitS_rel (P : Setoid (Fin n)) (B C : Finset (Fin n)) (x y : Fin n) :
    splitS P B C x y ↔ (x ∈ C ∩ B ∧ y ∈ C ∩ B) ∨ x = y ∨ (x ∉ B ∧ y ∉ B ∧ P x y) := Iff.rfl

lemma block_closed (P : Setoid (Fin n)) (B : Finset (Fin n)) (hB : IsBlock P B) {x y : Fin n}
    (hx : x ∈ B) (hxy : P x y) : y ∈ B := by
  obtain ⟨b, rfl⟩ := hB
  simp only [blockSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  rw [← hx]
  exact (Quotient.sound hxy).symm

lemma block_rel (P : Setoid (Fin n)) (B : Finset (Fin n)) (hB : IsBlock P B) {x y : Fin n}
    (hx : x ∈ B) (hy : y ∈ B) : P x y := by
  obtain ⟨b, rfl⟩ := hB
  simp only [blockSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
  exact Quotient.exact (hx.trans hy.symm)

/-- The iterated splitting `splitMax^[s]` of a highlighted partition. -/
lemma iter_split (H : HPart n) (hhl : IsHighlighted H) :
    ∀ s, s + 1 ≤ H.2.card → (splitMax^[s] H).2 ⊆ H.2 ∧
      (splitMax^[s] H).2.card = H.2.card - s ∧
      ∀ x y, (splitMax^[s] H).1 x y ↔ splitS H.1 H.2 (splitMax^[s] H).2 x y := by
  intro s
  induction s with
  | zero =>
    intro _
    refine ⟨subset_refl _, by simp, fun x y => ?_⟩
    simp only [Function.iterate_zero, id, splitS_rel, Finset.inter_self]
    constructor
    · intro hxy
      by_cases hx : x ∈ H.2
      · exact Or.inl ⟨hx, block_closed H.1 H.2 hhl hx hxy⟩
      · have hy : y ∉ H.2 := fun hy => hx (block_closed H.1 H.2 hhl hy (Setoid.symm' H.1 hxy))
        exact Or.inr (Or.inr ⟨hx, hy, hxy⟩)
    · rintro (⟨hx, hy⟩ | rfl | ⟨_, _, h⟩)
      · exact block_rel H.1 H.2 hhl hx hy
      · exact Setoid.refl' H.1 x
      · exact h
  | succ s ih =>
    intro hs
    obtain ⟨h1, h2, h3⟩ := ih (by omega)
    set G := splitMax^[s] H with hG
    have hne : G.2.Nonempty := Finset.card_pos.mp (by omega)
    set m := G.2.max' hne with hm
    have hmG : m ∈ G.2 := Finset.max'_mem _ _
    have hsplit : splitMax^[s + 1] H = splitOff G m := by
      rw [Function.iterate_succ_apply', ← hG, splitMax, dif_pos hne]
    rw [hsplit]
    refine ⟨(Finset.erase_subset m G.2).trans h1, ?_, ?_⟩
    · show (G.2.erase m).card = H.2.card - (s + 1)
      rw [Finset.card_erase_of_mem hmG, h2]
      omega
    · intro x y
      show splitSetoid G.1 m x y ↔ splitS H.1 H.2 (G.2.erase m) x y
      have hrel : splitSetoid G.1 m x y ↔ G.1 x y ∧ (x = m ↔ y = m) := by
        unfold splitSetoid
        rw [Setoid.inf_iff_and, Setoid.ker_def]
        constructor
        · rintro ⟨ha, hb⟩
          exact ⟨ha, by simpa using hb⟩
        · rintro ⟨ha, hb⟩
          exact ⟨ha, by simpa using hb⟩
      rw [hrel, h3, splitS_rel, splitS_rel]
      have hmB : m ∈ H.2 := h1 hmG
      simp only [Finset.mem_inter, Finset.mem_erase]
      constructor
      · rintro ⟨hxy, hxm⟩
        rcases hxy with ⟨⟨hx1, hx2⟩, hy1, hy2⟩ | rfl | ⟨hx, hy, hP⟩
        · by_cases hx : x = m
          · exact Or.inr (Or.inl (hx.trans (hxm.mp hx).symm))
          · have hy : y ≠ m := fun hy => hx (hxm.mpr hy)
            exact Or.inl ⟨⟨⟨hx, hx1⟩, hx2⟩, ⟨hy, hy1⟩, hy2⟩
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr ⟨hx, hy, hP⟩)
      · rintro (⟨⟨⟨hx, hx1⟩, hx2⟩, ⟨hy, hy1⟩, hy2⟩ | rfl | ⟨hx, hy, hP⟩)
        · exact ⟨Or.inl ⟨⟨hx1, hx2⟩, hy1, hy2⟩, ⟨fun h => absurd h hx, fun h => absurd h hy⟩⟩
        · exact ⟨Or.inr (Or.inl rfl), Iff.rfl⟩
        · have hxm : x ≠ m := fun h => hx (h ▸ hmB)
          have hym : y ≠ m := fun h => hy (h ▸ hmB)
          exact ⟨Or.inr (Or.inr ⟨hx, hy, hP⟩), ⟨fun h => absurd h hxm, fun h => absurd h hym⟩⟩

/-! ### Permutations inside a set -/

lemma exists_perm_map (Bp : Finset (Fin n)) : ∀ (m : ℕ) (X Y : Finset (Fin n)), X ⊆ Bp →
    Y ⊆ Bp → X.card = Y.card → (X \ Y).card = m →
    ∃ σ : Equiv.Perm (Fin n), (∀ x, x ∉ Bp → σ x = x) ∧ X.map σ.toEmbedding = Y := by
  intro m
  induction m with
  | zero =>
    intro X Y _ _ hc hm
    have hXY : X ⊆ Y := by
      rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at hm
      exact hm
    have hXeq : X = Y := Finset.eq_of_subset_of_card_le hXY (by rw [hc])
    refine ⟨1, fun x _ => rfl, ?_⟩
    rw [hXeq]
    ext y
    rw [Finset.mem_map_equiv]
    exact Iff.rfl
  | succ m ih =>
    intro X Y hX hY hc hm
    obtain ⟨a, ha⟩ : (X \ Y).Nonempty := Finset.card_pos.mp (by omega)
    have hYX : (Y \ X).card = (X \ Y).card := by
      have h1 := Finset.card_sdiff_add_card_inter X Y
      have h2 := Finset.card_sdiff_add_card_inter Y X
      rw [Finset.inter_comm] at h2
      omega
    obtain ⟨b, hb⟩ : (Y \ X).Nonempty := Finset.card_pos.mp (by omega)
    rw [Finset.mem_sdiff] at ha hb
    have hab : a ≠ b := fun h => hb.2 (h ▸ ha.1)
    set X' := X.map (Equiv.swap a b).toEmbedding with hX'def
    have hX'eq : X' = insert b (X.erase a) := by
      ext y
      rw [hX'def, Finset.mem_map_equiv, Equiv.symm_swap, Finset.mem_insert, Finset.mem_erase]
      by_cases hya : y = a
      · subst hya
        rw [Equiv.swap_apply_left]
        exact ⟨fun h => absurd h hb.2, fun h => by
          rcases h with h | h
          · exact absurd h hab
          · exact absurd rfl h.1⟩
      · by_cases hyb : y = b
        · subst hyb
          rw [Equiv.swap_apply_right]
          exact ⟨fun _ => Or.inl rfl, fun _ => ha.1⟩
        · rw [Equiv.swap_apply_of_ne_of_ne hya hyb]
          exact ⟨fun h => Or.inr ⟨hya, h⟩, fun h => by
            rcases h with h | h
            · exact absurd h hyb
            · exact h.2⟩
    have hX' : X' ⊆ Bp := by
      rw [hX'eq]
      intro y hy
      rw [Finset.mem_insert] at hy
      rcases hy with rfl | hy
      · exact hY hb.1
      · exact hX (Finset.mem_of_mem_erase hy)
    have hc' : X'.card = Y.card := by rw [hX'def, Finset.card_map]; exact hc
    have hsd : X' \ Y = (X \ Y).erase a := by
      rw [hX'eq]
      ext y
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨h1 | h1, h2⟩
        · exact absurd (h1 ▸ hb.1) h2
        · exact ⟨h1.1, h1.2, h2⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨Or.inr ⟨h1, h2⟩, h3⟩
    have hm' : (X' \ Y).card = m := by
      rw [hsd, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ha)]
      omega
    obtain ⟨σ', h1, h2⟩ := ih X' Y hX' hY hc' hm'
    refine ⟨σ' * Equiv.swap a b, ?_, ?_⟩
    · intro x hx
      have hxa : x ≠ a := fun h => hx (h ▸ hX ha.1)
      have hxb : x ≠ b := fun h => hx (h ▸ hY hb.1)
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hxa hxb, h1 x hx]
    · rw [← h2, hX'def, Finset.map_map]
      rfl

lemma perm_fix_mem (Bp : Finset (Fin n)) (σ : Equiv.Perm (Fin n)) (hσ : ∀ x, x ∉ Bp → σ x = x)
    (z : Fin n) : σ.symm z ∈ Bp ↔ z ∈ Bp := by
  constructor
  · intro h
    by_contra hz
    have h1 : σ.symm z = z := by
      rw [Equiv.symm_apply_eq]
      exact (hσ z hz).symm
    rw [h1] at h
    exact hz h
  · intro h
    by_contra hz
    have h1 := hσ _ hz
    rw [Equiv.apply_symm_apply] at h1
    rw [← h1] at hz
    exact hz h

lemma perm_fix_out (Bp : Finset (Fin n)) (σ : Equiv.Perm (Fin n)) (hσ : ∀ x, x ∉ Bp → σ x = x)
    (z : Fin n) (hz : z ∉ Bp) : σ.symm z = z := by
  have := hσ z hz
  rw [Equiv.symm_apply_eq]
  exact this.symm

/-! ### Orbit membership of split partitions -/

lemma perm_rel (π : Equiv.Perm (Fin n)) (μ : Setoid (Fin n)) (x y : Fin n) :
    (permPart π μ) x y ↔ μ (π.symm x) (π.symm y) := by
  unfold permPart
  rw [Setoid.comap_rel]

lemma hier_iter (k : ℕ) (h : HPart n) (ℓ j : ℕ) (hjℓ : j ≤ ℓ) (hℓk : ℓ ≤ k) :
    hier h k j = splitMax^[ℓ - j] (hier h k ℓ) := by
  unfold hier
  rw [← Function.iterate_add_apply]
  congr 1
  omega

lemma hier_card (k : ℕ) (h : HPart n) (hhl : IsHighlighted h) (hkc : h.2.card = k) (ℓ : ℕ)
    (hℓ1 : 1 ≤ ℓ) (hℓk : ℓ ≤ k) : IsHighlighted (hier h k ℓ) ∧ (hier h k ℓ).2.card = ℓ := by
  have hF := hier_facts k h hhl hkc (k - ℓ) (by omega)
  refine ⟨hF.1, ?_⟩
  show (splitMax^[k - ℓ] h).2.card = ℓ
  rw [hF.2.1]
  omega

lemma split_mem_orbit (k : ℕ) (h : HPart n) (hhl : IsHighlighted h) (hkc : h.2.card = k)
    (ℓ j : ℕ) (hj1 : 1 ≤ j) (hjℓ : j ≤ ℓ) (hℓk : ℓ ≤ k)
    (μ : HPart n) (hμ : μ ∈ Mcoll h k ℓ) (X : Finset (Fin n)) (hX : X ⊆ μ.2)
    (hXc : X.card = j) : splitS μ.1 μ.2 X ∈ McollCirc h k j := by
  obtain ⟨hHhl, hHc⟩ := hier_card k h hhl hkc ℓ (by omega) hℓk
  set H := hier h k ℓ with hH
  obtain ⟨hG1, hG2, hG3⟩ := iter_split H hHhl (ℓ - j) (by omega)
  set G := splitMax^[ℓ - j] H with hG
  have hGj : hier h k j = G := hier_iter k h ℓ j hjℓ hℓk
  obtain ⟨π, rfl⟩ := mem_horbit.mp hμ
  set X' := X.map π.symm.toEmbedding with hX'
  have hmemX' : ∀ z, z ∈ X' ↔ π z ∈ X := by
    intro z
    rw [hX', Finset.mem_map_equiv, Equiv.symm_symm]
  have hmemB : ∀ z, z ∈ (permHPart π H).2 ↔ π.symm z ∈ H.2 := by
    intro z
    simp only [permHPart, Finset.mem_map_equiv]
  have hX'H : X' ⊆ H.2 := by
    intro y hy
    rw [hmemX'] at hy
    have := (hmemB _).mp (hX hy)
    rwa [Equiv.symm_apply_apply] at this
  have hcard : G.2.card = X'.card := by
    rw [hG2, hHc, hX', Finset.card_map, hXc]
    omega
  obtain ⟨σ, hσfix, hσmap⟩ := exists_perm_map H.2 _ G.2 X' hG1 hX'H hcard rfl
  have hmemG : ∀ z, σ.symm z ∈ G.2 ↔ z ∈ X' := by
    intro z
    rw [← hσmap, Finset.mem_map_equiv]
  have key : permPart (π * σ) G.1 = splitS (permHPart π H).1 (permHPart π H).2 X := by
    ext x y
    have e : ∀ z, (π * σ).symm z = σ.symm (π.symm z) := fun z => rfl
    rw [perm_rel, hG3, splitS_rel, splitS_rel, e, e]
    have hA : ∀ z, σ.symm (π.symm z) ∈ G.2 ∩ H.2 ↔ z ∈ X ∩ (permHPart π H).2 := by
      intro z
      rw [Finset.mem_inter, Finset.mem_inter, hmemG, hmemX', Equiv.apply_symm_apply]
      constructor
      · rintro ⟨h1, _⟩
        exact ⟨h1, hX h1⟩
      · rintro ⟨h1, _⟩
        exact ⟨h1, hG1 ((hmemG _).mpr ((hmemX' _).mpr (by rw [Equiv.apply_symm_apply]; exact h1)))⟩
    have hBm : ∀ z, σ.symm (π.symm z) ∈ H.2 ↔ z ∈ (permHPart π H).2 := by
      intro z
      rw [perm_fix_mem H.2 σ hσfix, hmemB]
    have hinj : σ.symm (π.symm x) = σ.symm (π.symm y) ↔ x = y := by
      constructor
      · intro h1
        exact π.symm.injective (σ.symm.injective h1)
      · rintro rfl
        rfl
    rw [hA, hA, hBm, hBm, hinj]
    have hrel : ∀ x y, x ∉ (permHPart π H).2 → y ∉ (permHPart π H).2 →
        (H.1 (σ.symm (π.symm x)) (σ.symm (π.symm y)) ↔ (permHPart π H).1 x y) := by
      intro x y hx hy
      have hx' : π.symm x ∉ H.2 := fun h1 => hx ((hmemB _).mpr h1)
      have hy' : π.symm y ∉ H.2 := fun h1 => hy ((hmemB _).mpr h1)
      rw [perm_fix_out H.2 σ hσfix _ hx', perm_fix_out H.2 σ hσfix _ hy']
      show _ ↔ (permPart π H.1) x y
      rw [perm_rel]
    constructor
    · rintro (h1 | h1 | ⟨h1, h2, h3⟩)
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr ⟨h1, h2, (hrel x y h1 h2).mp h3⟩)
    · rintro (h1 | h1 | ⟨h1, h2, h3⟩)
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr ⟨h1, h2, (hrel x y h1 h2).mpr h3⟩)
  show splitS (permHPart π H).1 (permHPart π H).2 X ∈ orbit (unhighlight (hier h k j))
  rw [hGj, ← key]
  exact mem_orbit.mpr ⟨π * σ, rfl⟩

lemma splitS_empty (P : Setoid (Fin n)) (B : Finset (Fin n)) (b₀ : Fin n) :
    splitS P B ∅ = splitS P B {b₀} := by
  ext x y
  rw [splitS_rel, splitS_rel]
  simp only [Finset.empty_inter, Finset.notMem_empty, false_and, false_or,
    Finset.mem_inter, Finset.mem_singleton]
  constructor
  · rintro (h | h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · rintro (⟨⟨rfl, _⟩, rfl, _⟩ | h | h)
    · exact Or.inl rfl
    · exact Or.inl h
    · exact Or.inr h

/-! ### The inclusion–exclusion step of Lemma 6.14 -/

section IE

variable (P : Setoid (Fin n)) (B : Finset (Fin n))

/-- `τ_J`: the value `v` on `J`, `0` on `B \ J`, and `τ` elsewhere. -/
noncomputable def tauJ (J : Finset (Fin n)) (τ : Quotient P → ZMod q) (v : ZMod q) :
    Quotient (splitS P B J) → ZMod q :=
  Quotient.lift (fun x => if x ∈ B then (if x ∈ J then v else 0) else τ (blk P x)) (by
    intro x y hxy
    rcases hxy with ⟨hx, hy⟩ | h | ⟨hx, hy, hP⟩
    · rw [Finset.mem_inter] at hx hy
      simp only [if_pos hx.2, if_pos hx.1, if_pos hy.2, if_pos hy.1]
    · rw [h]
    · simp only [if_neg hx, if_neg hy]
      exact congrArg τ (Quotient.sound hP))

lemma tauJ_blk (J : Finset (Fin n)) (τ : Quotient P → ZMod q) (v : ZMod q) (x : Fin n) :
    tauJ P B J τ v (blk (splitS P B J) x) =
      if x ∈ B then (if x ∈ J then v else 0) else τ (blk P x) := rfl

/-- The common conditions `T`. -/
def Tc (τ : Quotient P → ZMod q) (v : ZMod q) (σ : Inp n q) : Prop :=
  (∀ x, x ∉ B → ∑ y ∈ blockSet P (blk P x), σ y = τ (blk P x)) ∧ ∑ y ∈ B, σ y = v

lemma mem_blockSet (P' : Setoid (Fin n)) (x y : Fin n) : y ∈ blockSet P' (blk P' x) ↔ P' y x := by
  simp only [blockSet, Finset.mem_filter, Finset.mem_univ, true_and]
  exact Quotient.eq

lemma memSplus (hB : IsBlock P B) (τ : Quotient P → ZMod q) (v : ZMod q)
    (hv : ∀ x ∈ B, τ (blk P x) = v) (hBne : B.Nonempty) (σ : Inp n q) :
    σ ∈ SsetL P {S | B ⊆ S} τ ↔ Tc P B τ v σ ∧ B ⊆ supp σ := by
  simp only [SsetL, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
  have hBset : ∀ x ∈ B, blockSet P (blk P x) = B := by
    intro x hx
    ext y
    rw [mem_blockSet]
    constructor
    · intro hyx
      exact block_closed P B hB hx (Setoid.symm' P hyx)
    · intro hy
      exact block_rel P B hB hy hx
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨fun x _ => ?_, ?_⟩, h2⟩
    · have := congrFun h1 (blk P x)
      simpa [tauOf] using this
    · obtain ⟨b₀, hb₀⟩ := hBne
      have := congrFun h1 (blk P b₀)
      simp only [tauOf] at this
      rw [hBset b₀ hb₀, hv b₀ hb₀] at this
      exact this
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨?_, h3⟩
    funext Bq
    obtain ⟨x, rfl⟩ := Quotient.exists_rep Bq
    show ∑ i ∈ blockSet P (blk P x), σ i = τ (blk P x)
    by_cases hx : x ∈ B
    · rw [hBset x hx, hv x hx]
      exact h2
    · exact h1 x hx

lemma blockSet_splitS (hB : IsBlock P B) (J : Finset (Fin n)) (hJ : J ⊆ B) (x : Fin n) :
    blockSet (splitS P B J) (blk (splitS P B J) x) =
      if x ∈ B then (if x ∈ J then J else {x}) else blockSet P (blk P x) := by
  ext y
  rw [mem_blockSet, splitS_rel]
  by_cases hx : x ∈ B
  · rw [if_pos hx]
    by_cases hxJ : x ∈ J
    · rw [if_pos hxJ]
      have hxJB : x ∈ J ∩ B := Finset.mem_inter.mpr ⟨hxJ, hx⟩
      constructor
      · rintro (⟨hy, _⟩ | rfl | ⟨_, h2, _⟩)
        · exact (Finset.mem_inter.mp hy).1
        · exact hxJ
        · exact absurd hx h2
      · intro hy
        exact Or.inl ⟨Finset.mem_inter.mpr ⟨hy, hJ hy⟩, hxJB⟩
    · rw [if_neg hxJ, Finset.mem_singleton]
      constructor
      · rintro (⟨_, h2⟩ | rfl | ⟨_, h2, _⟩)
        · exact absurd (Finset.mem_inter.mp h2).1 hxJ
        · rfl
        · exact absurd hx h2
      · rintro rfl
        exact Or.inr (Or.inl rfl)
  · rw [if_neg hx, mem_blockSet]
    constructor
    · rintro (⟨_, h2⟩ | rfl | ⟨_, _, h3⟩)
      · exact absurd (Finset.mem_inter.mp h2).2 hx
      · exact Setoid.refl' P y
      · exact h3
    · intro hyx
      have hy : y ∉ B := fun hy => hx (block_closed P B hB hy hyx)
      exact Or.inr (Or.inr ⟨hy, hx, hyx⟩)

lemma memSJ (hB : IsBlock P B) (J : Finset (Fin n)) (hJ : J ⊆ B) (τ : Quotient P → ZMod q)
    (v : ZMod q) (hJv : J.Nonempty ∨ v = 0) (σ : Inp n q) :
    σ ∈ Sset (splitS P B J) (tauJ P B J τ v) ↔ Tc P B τ v σ ∧ supp σ ∩ B ⊆ J := by
  simp only [Sset, Finset.mem_filter, Finset.mem_univ, true_and]
  have hsplit : ∑ y ∈ B, σ y = ∑ y ∈ J, σ y + ∑ y ∈ B \ J, σ y := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hJ]
  constructor
  · intro h
    have hc : ∀ x, ∑ y ∈ blockSet (splitS P B J) (blk (splitS P B J) x), σ y =
        tauJ P B J τ v (blk (splitS P B J) x) := fun x => congrFun h _
    have hz : ∀ x ∈ B \ J, σ x = 0 := by
      intro x hx
      rw [Finset.mem_sdiff] at hx
      have := hc x
      rw [blockSet_splitS P B hB J hJ, if_pos hx.1, if_neg hx.2, Finset.sum_singleton,
        tauJ_blk, if_pos hx.1, if_neg hx.2] at this
      exact this
    have hzsum : ∑ y ∈ B \ J, σ y = 0 := Finset.sum_eq_zero hz
    refine ⟨⟨fun x hx => ?_, ?_⟩, ?_⟩
    · have := hc x
      rw [blockSet_splitS P B hB J hJ, if_neg hx, tauJ_blk, if_neg hx] at this
      exact this
    · rw [hsplit, hzsum, add_zero]
      rcases hJv with ⟨j₀, hj₀⟩ | hv0
      · have := hc j₀
        rw [blockSet_splitS P B hB J hJ, if_pos (hJ hj₀), if_pos hj₀, tauJ_blk,
          if_pos (hJ hj₀), if_pos hj₀] at this
        exact this
      · by_cases hJe : J.Nonempty
        · obtain ⟨j₀, hj₀⟩ := hJe
          have := hc j₀
          rw [blockSet_splitS P B hB J hJ, if_pos (hJ hj₀), if_pos hj₀, tauJ_blk,
            if_pos (hJ hj₀), if_pos hj₀] at this
          exact this
        · rw [Finset.not_nonempty_iff_eq_empty] at hJe
          rw [hJe, Finset.sum_empty, hv0]
    · intro x hx
      rw [Finset.mem_inter] at hx
      by_contra hxJ
      have := hz x (Finset.mem_sdiff.mpr ⟨hx.2, hxJ⟩)
      simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact hx.1 this
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have hz : ∀ x ∈ B \ J, σ x = 0 := by
      intro x hx
      rw [Finset.mem_sdiff] at hx
      by_contra hσ
      have : x ∈ supp σ ∩ B := by
        simp only [Finset.mem_inter, supp, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hσ, hx.1⟩
      exact hx.2 (h3 this)
    have hzsum : ∑ y ∈ B \ J, σ y = 0 := Finset.sum_eq_zero hz
    funext Bq
    obtain ⟨x, rfl⟩ := Quotient.exists_rep Bq
    show ∑ y ∈ blockSet (splitS P B J) (blk (splitS P B J) x), σ y =
      tauJ P B J τ v (blk (splitS P B J) x)
    rw [blockSet_splitS P B hB J hJ, tauJ_blk]
    by_cases hx : x ∈ B
    · rw [if_pos hx, if_pos hx]
      by_cases hxJ : x ∈ J
      · rw [if_pos hxJ, if_pos hxJ, ← h2, hsplit, hzsum, add_zero]
      · rw [if_neg hxJ, if_neg hxJ, Finset.sum_singleton]
        exact hz x (Finset.mem_sdiff.mpr ⟨hx, hxJ⟩)
    · rw [if_neg hx, if_neg hx]
      exact h1 x hx

lemma incl_excl (Z : Finset (Fin n)) (hZ : Z ⊆ B) :
    ∑ J ∈ B.powerset, (-1 : ℂ) ^ (B \ J).card * (if Z ⊆ J then 1 else 0) =
      if Z = B then 1 else 0 := by
  by_cases hZB : Z = B
  · rw [if_pos hZB, Finset.sum_eq_single B]
    · rw [Finset.sdiff_self, Finset.card_empty, pow_zero, if_pos (hZB ▸ subset_refl Z), mul_one]
    · intro J hJ hJB
      have hJB' : J ⊆ B := Finset.mem_powerset.mp hJ
      rw [if_neg, mul_zero]
      intro hZJ
      exact hJB (Finset.Subset.antisymm hJB' (hZB ▸ hZJ))
    · intro h
      exact absurd (Finset.mem_powerset.mpr (subset_refl B)) h
  · rw [if_neg hZB]
    obtain ⟨b, hbB, hbZ⟩ : ∃ b ∈ B, b ∉ Z := by
      by_contra hcon
      push Not at hcon
      exact hZB (Finset.Subset.antisymm hZ hcon)
    have hnot : b ∉ B.erase b := Finset.notMem_erase b B
    rw [← Finset.insert_erase hbB, Finset.sum_powerset_insert hnot, ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro J hJ
    have hJ' : J ⊆ B.erase b := Finset.mem_powerset.mp hJ
    have hbJ : b ∉ J := fun h => hnot (hJ' h)
    rw [Finset.insert_erase hbB]
    have hcard : (B \ J).card = (B \ insert b J).card + 1 := by
      have h1 : B \ J = insert b (B \ insert b J) := by
        ext y
        simp only [Finset.mem_sdiff, Finset.mem_insert]
        constructor
        · rintro ⟨hy, hyJ⟩
          by_cases hyb : y = b
          · exact Or.inl hyb
          · exact Or.inr ⟨hy, fun h => h.elim hyb hyJ⟩
        · rintro (rfl | ⟨hy, hyJ⟩)
          · exact ⟨hbB, hbJ⟩
          · exact ⟨hy, fun h => hyJ (Or.inr h)⟩
      rw [h1, Finset.card_insert_of_notMem]
      simp
    have hsub : Z ⊆ insert b J ↔ Z ⊆ J := by
      constructor
      · intro h y hy
        have := h hy
        rw [Finset.mem_insert] at this
        rcases this with rfl | h2
        · exact absurd hy hbZ
        · exact h2
      · intro h
        exact h.trans (Finset.subset_insert b J)
    rw [hcard, pow_succ]
    by_cases hZJ : Z ⊆ J
    · rw [if_pos hZJ, if_pos (hsub.mpr hZJ)]
      ring
    · rw [if_neg hZJ, if_neg (fun h => hZJ (hsub.mp h))]
      ring

end IE

section IE2

variable (P : Setoid (Fin n)) (B : Finset (Fin n))

/-- `|β⁺[μ,τ]|² ≤ 2^{|B|} Σ_{J ⊆ B} |β[μ_J, τ_J]|²` (the `J = ∅` term only when `v = 0`). -/
lemma beta_plus_le (hB : IsBlock P B) (hBne : B.Nonempty) (τ : Quotient P → ZMod q)
    (v : ZMod q) (hv : ∀ x ∈ B, τ (blk P x) = v) (α : Inp n q → ℂ) :
    ‖∑ σ ∈ SsetL P {S | B ⊆ S} τ, α σ‖ ^ 2 ≤
      (2 : ℝ) ^ B.card * ∑ J ∈ B.powerset, (if J.Nonempty ∨ v = 0 then
        ‖∑ σ ∈ Sset (splitS P B J) (tauJ P B J τ v), α σ‖ ^ 2 else 0) := by
  set γ : Finset (Fin n) → ℂ := fun J =>
    ∑ σ, if Tc P B τ v σ ∧ supp σ ∩ B ⊆ J then α σ else 0 with hγ
  have hplus : ∑ σ ∈ SsetL P {S | B ⊆ S} τ, α σ =
      ∑ J ∈ B.powerset, (-1 : ℂ) ^ (B \ J).card * γ J := by
    rw [← Finset.univ_inter (SsetL P {S | B ⊆ S} τ), ← Finset.sum_ite_mem]
    simp only [hγ, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun σ _ => ?_)
    have hZ : supp σ ∩ B ⊆ B := Finset.inter_subset_right
    have hie := incl_excl B (supp σ ∩ B) hZ
    by_cases hT : Tc P B τ v σ
    · have e1 : ∀ J ∈ B.powerset, (-1 : ℂ) ^ (B \ J).card *
          (if Tc P B τ v σ ∧ supp σ ∩ B ⊆ J then α σ else 0) =
          ((-1 : ℂ) ^ (B \ J).card * (if supp σ ∩ B ⊆ J then 1 else 0)) * α σ := by
        intro J _
        by_cases hJ : supp σ ∩ B ⊆ J
        · rw [if_pos ⟨hT, hJ⟩, if_pos hJ]
          ring
        · rw [if_neg (fun h => hJ h.2), if_neg hJ]
          ring
      rw [Finset.sum_congr rfl e1, ← Finset.sum_mul, hie]
      have hmem : σ ∈ SsetL P {S | B ⊆ S} τ ↔ supp σ ∩ B = B := by
        rw [memSplus P B hB τ v hv hBne σ, Finset.inter_eq_right]
        exact ⟨fun h => h.2, fun h => ⟨hT, h⟩⟩
      by_cases hZB : supp σ ∩ B = B
      · rw [if_pos (hmem.mpr hZB), if_pos hZB, one_mul]
      · rw [if_neg (fun h => hZB (hmem.mp h)), if_neg hZB, zero_mul]
    · have hmem : σ ∉ SsetL P {S | B ⊆ S} τ := by
        rw [memSplus P B hB τ v hv hBne σ]
        exact fun h => hT h.1
      rw [if_neg hmem]
      symm
      apply Finset.sum_eq_zero
      intro J _
      rw [if_neg (fun h => hT h.1), mul_zero]
  have hγJ : ∀ J ∈ B.powerset, ‖γ J‖ ^ 2 = (if J.Nonempty ∨ v = 0 then
      ‖∑ σ ∈ Sset (splitS P B J) (tauJ P B J τ v), α σ‖ ^ 2 else 0) := by
    intro J hJ
    have hJB : J ⊆ B := Finset.mem_powerset.mp hJ
    by_cases hJv : J.Nonempty ∨ v = 0
    · rw [if_pos hJv]
      congr 2
      rw [← Finset.univ_inter (Sset (splitS P B J) (tauJ P B J τ v)), ← Finset.sum_ite_mem]
      refine Finset.sum_congr rfl (fun σ _ => ?_)
      by_cases hm : σ ∈ Sset (splitS P B J) (tauJ P B J τ v)
      · rw [if_pos hm, if_pos ((memSJ P B hB J hJB τ v hJv σ).mp hm)]
      · rw [if_neg hm, if_neg (fun h => hm ((memSJ P B hB J hJB τ v hJv σ).mpr h))]
    · rw [if_neg hJv]
      push Not at hJv
      have hJe : J = ∅ := hJv.1
      have h0 : γ J = 0 := by
        apply Finset.sum_eq_zero
        intro σ _
        rw [if_neg]
        rintro ⟨⟨_, h2⟩, h3⟩
        rw [hJe] at h3
        have hz : ∀ y ∈ B, σ y = 0 := by
          intro y hy
          by_contra hσ
          have : y ∈ supp σ ∩ B := by
            simp only [Finset.mem_inter, supp, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hσ, hy⟩
          exact Finset.notMem_empty y (h3 this)
        rw [Finset.sum_eq_zero hz] at h2
        exact hJv.2 h2.symm
      rw [h0, norm_zero]
      norm_num
  have h1 : ‖∑ σ ∈ SsetL P {S | B ⊆ S} τ, α σ‖ ≤ ∑ J ∈ B.powerset, ‖γ J‖ := by
    rw [hplus]
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl (fun J _ => ?_)
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  have h2 : (∑ J ∈ B.powerset, ‖γ J‖) ^ 2 ≤ B.powerset.card * ∑ J ∈ B.powerset, ‖γ J‖ ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  rw [Finset.card_powerset] at h2
  calc ‖∑ σ ∈ SsetL P {S | B ⊆ S} τ, α σ‖ ^ 2 ≤ (∑ J ∈ B.powerset, ‖γ J‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ ((2 ^ B.card : ℕ) : ℝ) * ∑ J ∈ B.powerset, ‖γ J‖ ^ 2 := h2
    _ = _ := by
        push_cast
        rw [Finset.sum_congr rfl hγJ]

end IE2

/-! ### The targets `(μ_J, τ_J)` and their fibers -/

section Targets

variable (h : HPart n) (k ℓ : ℕ)

lemma mem_orbit_self (μ : Setoid (Fin n)) : μ ∈ orbit μ :=
  mem_orbit.mpr ⟨1, congrArg Prod.fst (permHPart_one (μ, ∅))⟩

/-- The value of `τ` on the highlighted block. -/
noncomputable def vB (p : RelaxedIdx (fun μ : Mcoll h k ℓ => μ.1.1) q) : ZMod q :=
  if hB : p.1.1.2.Nonempty then p.2 (blk p.1.1.1 (p.1.1.2.min' hB)) else 0

/-- A default index of the plain collection `M_{∘j}`. -/
noncomputable def y0 (j : ℕ) : RelaxedIdx (fun ν : McollCirc h k j => id ν.1) q :=
  ⟨⟨(hier h k j).1, mem_orbit_self _⟩, fun _ => 0⟩

/-- The target `(μ_J, τ_J) ∈ M_{∘ max j 1}` of `((μ, τ), J)`. -/
noncomputable def tgt (j : ℕ)
    (x : Σ _p : RelaxedIdx (fun μ : Mcoll h k ℓ => μ.1.1) q, Finset (Fin n)) :
    RelaxedIdx (fun ν : McollCirc h k (max j 1) => id ν.1) q :=
  if hx : splitS x.1.1.1.1 x.1.1.1.2 x.2 ∈ McollCirc h k (max j 1) then
    ⟨⟨splitS x.1.1.1.1 x.1.1.1.2 x.2, hx⟩, tauJ x.1.1.1.1 x.1.1.1.2 x.2 x.1.2 (vB h k ℓ x.1)⟩
  else y0 h k (max j 1)

/-- The pairs `((μ, τ), J)` with `i ∈ B_μ`, `|J| = j` (and `v = 0` when `j = 0`). -/
noncomputable def Dom (j : ℕ) (i : Fin n) :
    Finset (Σ _p : RelaxedIdx (fun μ : Mcoll h k ℓ => μ.1.1) q, Finset (Fin n)) :=
  (Finset.univ.filter (fun p : RelaxedIdx (fun μ : Mcoll h k ℓ => μ.1.1) q =>
    i ∈ p.1.1.2 ∧ (j ≠ 0 ∨ vB h k ℓ p = 0))).sigma (fun p => p.1.1.2.powersetCard j)

lemma mcoll_mem_facts (hhl : IsHighlighted h) (hkc : h.2.card = k) (hℓ1 : 1 ≤ ℓ) (hℓk : ℓ ≤ k)
    (μ : HPart n) (hμ : μ ∈ Mcoll h k ℓ) : IsHighlighted μ ∧ μ.2.card = ℓ := by
  obtain ⟨hH, hHc⟩ := hier_card k h hhl hkc ℓ hℓ1 hℓk
  obtain ⟨π, rfl⟩ := mem_horbit.mp hμ
  exact ⟨isHighlighted_perm π _ hH, by rw [card_perm, hHc]⟩

lemma vB_spec (p : RelaxedIdx (fun μ : Mcoll h k ℓ => μ.1.1) q)
    (hB : IsBlock p.1.1.1 p.1.1.2) : ∀ x ∈ p.1.1.2, p.2 (blk p.1.1.1 x) = vB h k ℓ p := by
  intro x hx
  have hne : p.1.1.2.Nonempty := ⟨x, hx⟩
  unfold vB
  rw [dif_pos hne]
  have hb : blk p.1.1.1 x = blk p.1.1.1 (p.1.1.2.min' hne) :=
    Quotient.sound (block_rel _ _ hB hx (Finset.min'_mem _ _))
  rw [hb]

lemma dom_mem (hhl : IsHighlighted h) (hkc : h.2.card = k) (hℓ1 : 1 ≤ ℓ) (hℓk : ℓ ≤ k)
    (j : ℕ) (hjℓ : j ≤ ℓ) (i : Fin n)
    (x : Σ _p : RelaxedIdx (fun μ : Mcoll h k ℓ => μ.1.1) q, Finset (Fin n))
    (hx : x ∈ Dom h k ℓ j i) : splitS x.1.1.1.1 x.1.1.1.2 x.2 ∈ McollCirc h k (max j 1) := by
  rw [Dom, Finset.mem_sigma, Finset.mem_powersetCard] at hx
  obtain ⟨_, hJB, hJc⟩ := hx
  have hfac := mcoll_mem_facts h k ℓ hhl hkc hℓ1 hℓk x.1.1.1 x.1.1.2
  by_cases hj : j = 0
  · subst hj
    have hJe : x.2 = ∅ := Finset.card_eq_zero.mp hJc
    obtain ⟨b₀, hb₀⟩ : x.1.1.1.2.Nonempty := Finset.card_pos.mp (by rw [hfac.2]; omega)
    rw [hJe, splitS_empty _ _ b₀]
    exact split_mem_orbit k h hhl hkc ℓ 1 le_rfl hℓ1 hℓk x.1.1.1 x.1.1.2 {b₀}
      (Finset.singleton_subset_iff.mpr hb₀) (Finset.card_singleton _)
  · have hmax : max j 1 = j := max_eq_left (by omega)
    rw [hmax]
    exact split_mem_orbit k h hhl hkc ℓ j (by omega) hjℓ hℓk x.1.1.1 x.1.1.2 x.2 hJB hJc

lemma tgt_of_mem (j : ℕ) (x : Σ _p : RelaxedIdx (fun μ : Mcoll h k ℓ => μ.1.1) q, Finset (Fin n))
    (hx : splitS x.1.1.1.1 x.1.1.1.2 x.2 ∈ McollCirc h k (max j 1)) :
    tgt h k ℓ j x = ⟨⟨splitS x.1.1.1.1 x.1.1.1.2 x.2, hx⟩,
      tauJ x.1.1.1.1 x.1.1.1.2 x.2 x.1.2 (vB h k ℓ x.1)⟩ := by
  unfold tgt
  rw [dif_pos hx]

end Targets

lemma rel_of_split (P : Setoid (Fin n)) (B J : Finset (Fin n)) (hB : IsBlock P B) (x y : Fin n) :
    P x y ↔ (x ∈ B ∧ y ∈ B) ∨ (x ∉ B ∧ y ∉ B ∧ splitS P B J x y) := by
  constructor
  · intro hxy
    by_cases hx : x ∈ B
    · exact Or.inl ⟨hx, block_closed P B hB hx hxy⟩
    · have hy : y ∉ B := fun hy => hx (block_closed P B hB hy (Setoid.symm' P hxy))
      exact Or.inr ⟨hx, hy, Or.inr (Or.inr ⟨hx, hy, hxy⟩)⟩
  · rintro (⟨hx, hy⟩ | ⟨hx, _, h3⟩)
    · exact block_rel P B hB hx hy
    · rcases h3 with ⟨h4, _⟩ | rfl | ⟨_, _, h6⟩
      · exact absurd (Finset.mem_inter.mp h4).2 hx
      · exact Setoid.refl' P x
      · exact h6

lemma split_inj_aux (P₁ P₂ : Setoid (Fin n)) (B J : Finset (Fin n)) (hB₁ : IsBlock P₁ B)
    (hB₂ : IsBlock P₂ B) (hS : splitS P₁ B J = splitS P₂ B J) : P₁ = P₂ := by
  ext x y
  rw [rel_of_split P₁ B J hB₁, rel_of_split P₂ B J hB₂, hS]

lemma tau_eq_aux (P : Setoid (Fin n)) (B J : Finset (Fin n)) (hJ : J ⊆ B)
    (τ₁ τ₂ : Quotient P → ZMod q) (v₁ v₂ : ZMod q) (hv₁ : ∀ x ∈ B, τ₁ (blk P x) = v₁)
    (hv₂ : ∀ x ∈ B, τ₂ (blk P x) = v₂) (hJv : J.Nonempty ∨ (v₁ = 0 ∧ v₂ = 0))
    (hτ : tauJ P B J τ₁ v₁ = tauJ P B J τ₂ v₂) : τ₁ = τ₂ := by
  have hv : v₁ = v₂ := by
    rcases hJv with ⟨j₀, hj₀⟩ | ⟨h1, h2⟩
    · have := congrFun hτ (blk (splitS P B J) j₀)
      rw [tauJ_blk, tauJ_blk, if_pos (hJ hj₀), if_pos hj₀, if_pos (hJ hj₀), if_pos hj₀] at this
      exact this
    · rw [h1, h2]
  funext Bq
  obtain ⟨z, rfl⟩ := Quotient.exists_rep Bq
  show τ₁ (blk P z) = τ₂ (blk P z)
  by_cases hz : z ∈ B
  · rw [hv₁ z hz, hv₂ z hz, hv]
  · have := congrFun hτ (blk (splitS P B J) z)
    rw [tauJ_blk, tauJ_blk, if_neg hz, if_neg hz] at this
    exact this

lemma card_contain (u : Fin n) (k : ℕ) (hk : 1 ≤ k) :
    ((Finset.univ.powersetCard k).filter (fun D : Finset (Fin n) => u ∈ D)).card ≤
      n ^ (k - 1) := by
  calc ((Finset.univ.powersetCard k).filter (fun D : Finset (Fin n) => u ∈ D)).card
      ≤ ((Finset.univ : Finset (Fin n)).powersetCard (k - 1)).card := by
        refine Finset.card_le_card_of_injOn (fun D => D.erase u) ?_ ?_
        · intro D hD
          simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_powersetCard] at hD
          simp only [Finset.mem_coe, Finset.mem_powersetCard]
          refine ⟨Finset.subset_univ _, ?_⟩
          rw [Finset.card_erase_of_mem hD.2, hD.1.2]
        · intro D hD D' hD' h
          simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_powersetCard] at hD hD'
          have h1 := congrArg (insert u) h
          simp only [Finset.insert_erase hD.2, Finset.insert_erase hD'.2] at h1
          exact h1
    _ = n.choose (k - 1) := by rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    _ ≤ n ^ (k - 1) := Nat.choose_le_pow n (k - 1)

section Fibers

variable (h : HPart n) (k ℓ : ℕ)

lemma tgt_inj (hhl : IsHighlighted h) (hkc : h.2.card = k) (hℓ1 : 1 ≤ ℓ) (hℓk : ℓ ≤ k)
    (j : ℕ) (hjℓ : j ≤ ℓ) (i : Fin n)
    (x₁ x₂ : Σ _p : RelaxedIdx (fun μ : Mcoll h k ℓ => μ.1.1) q, Finset (Fin n))
    (h1 : x₁ ∈ Dom h k ℓ j i) (h2 : x₂ ∈ Dom h k ℓ j i)
    (ht : tgt h k ℓ j x₁ = tgt h k ℓ j x₂)
    (hJ : x₁.2 = x₂.2) (hE : x₁.1.1.1.2 \ x₁.2 = x₂.1.1.1.2 \ x₂.2) : x₁ = x₂ := by
  have hm1 := dom_mem h k ℓ hhl hkc hℓ1 hℓk j hjℓ i x₁ h1
  have hm2 := dom_mem h k ℓ hhl hkc hℓ1 hℓk j hjℓ i x₂ h2
  rw [tgt_of_mem h k ℓ j x₁ hm1, tgt_of_mem h k ℓ j x₂ hm2] at ht
  have hf1 := mcoll_mem_facts h k ℓ hhl hkc hℓ1 hℓk x₁.1.1.1 x₁.1.1.2
  have hf2 := mcoll_mem_facts h k ℓ hhl hkc hℓ1 hℓk x₂.1.1.1 x₂.1.1.2
  have hv1 := vB_spec h k ℓ x₁.1 hf1.1
  have hv2 := vB_spec h k ℓ x₂.1 hf2.1
  rw [Dom, Finset.mem_sigma, Finset.mem_filter, Finset.mem_powersetCard] at h1 h2
  obtain ⟨⟨⟨⟨P₁, B₁⟩, hm₁⟩, τ₁⟩, J₁⟩ := x₁
  obtain ⟨⟨⟨⟨P₂, B₂⟩, hm₂⟩, τ₂⟩, J₂⟩ := x₂
  have hJ' : J₁ = J₂ := hJ
  have hE' : B₁ \ J₁ = B₂ \ J₂ := hE
  have hJB1 : J₁ ⊆ B₁ := h1.2.1
  have hJB2 : J₂ ⊆ B₂ := h2.2.1
  subst hJ'
  have hB : B₁ = B₂ := by
    rw [← Finset.union_sdiff_of_subset hJB1, hE', Finset.union_sdiff_of_subset hJB2]
  subst hB
  have hS : splitS P₁ B₁ J₁ = splitS P₂ B₁ J₁ := congrArg (fun r => r.1.1) ht
  have hP : P₁ = P₂ := split_inj_aux P₁ P₂ B₁ J₁ hf1.1 hf2.1 hS
  subst hP
  have hτJ := eq_of_heq (Sigma.mk.inj_iff.mp ht).2
  have hJv : J₁.Nonempty ∨ (vB h k ℓ ⟨⟨(P₁, B₁), hm₁⟩, τ₁⟩ = 0 ∧
      vB h k ℓ ⟨⟨(P₁, B₁), hm₂⟩, τ₂⟩ = 0) := by
    by_cases hj : j = 0
    · right
      exact ⟨h1.1.2.2.resolve_left (by omega), h2.1.2.2.resolve_left (by omega)⟩
    · left
      exact Finset.card_pos.mp (by rw [h1.2.2]; omega)
  have hτ := tau_eq_aux P₁ B₁ J₁ hJB1 τ₁ τ₂ _ _ hv1 hv2 hJv hτJ
  subst hτ
  rfl

lemma fiber_pos (hhl : IsHighlighted h) (hkc : h.2.card = k) (hℓ1 : 1 ≤ ℓ) (hℓk : ℓ ≤ k)
    (j : ℕ) (hj1 : 1 ≤ j) (hjℓ : j ≤ ℓ) (i : Fin n)
    (y : RelaxedIdx (fun ν : McollCirc h k (max j 1) => id ν.1) q) :
    ((Dom h k ℓ j i).filter (fun x => tgt h k ℓ j x = y)).card ≤ 2 * n ^ (ℓ - j) := by
  set ν := y.1.1 with hν
  set T1 := ((Finset.univ : Finset (Fin n)).powersetCard (ℓ - j)).image
    (fun E => (blockSet ν (blk ν i), E)) with hT1
  set T2 := ((Finset.univ : Finset (Fin n)).image (fun z => blockSet ν (blk ν z))) ×ˢ
    (((Finset.univ : Finset (Fin n)).powersetCard (ℓ - j)).filter (fun E => i ∈ E)) with hT2
  have hmaps : Set.MapsTo
      (fun x : (Σ _p : RelaxedIdx (fun μ : Mcoll h k ℓ => μ.1.1) q, Finset (Fin n)) =>
        (x.2, x.1.1.1.2 \ x.2))
      ↑((Dom h k ℓ j i).filter (fun x => tgt h k ℓ j x = y)) ↑(T1 ∪ T2) := by
    intro x hx
    simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_coe] at hx
    obtain ⟨hxD, hxy⟩ := hx
    have hm := dom_mem h k ℓ hhl hkc hℓ1 hℓk j hjℓ i x hxD
    have hν' : ν = splitS x.1.1.1.1 x.1.1.1.2 x.2 := by
      rw [hν, ← hxy, tgt_of_mem h k ℓ j x hm]
    have hd := hxD
    rw [Dom, Finset.mem_sigma, Finset.mem_filter, Finset.mem_powersetCard] at hd
    have hf := mcoll_mem_facts h k ℓ hhl hkc hℓ1 hℓk x.1.1.1 x.1.1.2
    have hEc : (x.1.1.1.2 \ x.2).card = ℓ - j := by
      rw [Finset.card_sdiff_of_subset hd.2.1, hf.2, hd.2.2]
    have hEmem : x.1.1.1.2 \ x.2 ∈ (Finset.univ : Finset (Fin n)).powersetCard (ℓ - j) :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hEc⟩
    rw [Finset.coe_union, Set.mem_union]
    by_cases hiJ : i ∈ x.2
    · left
      rw [Finset.mem_coe, hT1, Finset.mem_image]
      refine ⟨_, hEmem, ?_⟩
      rw [hν', blockSet_splitS _ _ hf.1 x.2 hd.2.1 i, if_pos hd.1.2.1, if_pos hiJ]
    · right
      rw [Finset.mem_coe, hT2, Finset.mem_product, Finset.mem_image, Finset.mem_filter]
      obtain ⟨j₀, hj₀⟩ : x.2.Nonempty := Finset.card_pos.mp (by rw [hd.2.2]; omega)
      refine ⟨⟨j₀, Finset.mem_univ _, ?_⟩, hEmem, ?_⟩
      · rw [hν', blockSet_splitS _ _ hf.1 x.2 hd.2.1 j₀, if_pos (hd.2.1 hj₀), if_pos hj₀]
      · exact Finset.mem_sdiff.mpr ⟨hd.1.2.1, hiJ⟩
  have hinj : Set.InjOn
      (fun x : (Σ _p : RelaxedIdx (fun μ : Mcoll h k ℓ => μ.1.1) q, Finset (Fin n)) =>
        (x.2, x.1.1.1.2 \ x.2))
      ↑((Dom h k ℓ j i).filter (fun x => tgt h k ℓ j x = y)) := by
    intro x₁ hx₁ x₂ hx₂ he
    simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_coe] at hx₁ hx₂
    have he' := Prod.mk.inj he
    exact tgt_inj h k ℓ hhl hkc hℓ1 hℓk j hjℓ i x₁ x₂ hx₁.1 hx₂.1 (hx₁.2.trans hx₂.2.symm)
      he'.1 he'.2
  have hc := Finset.card_le_card_of_injOn _ hmaps hinj
  have hT1c : T1.card ≤ n ^ (ℓ - j) := by
    calc T1.card ≤ ((Finset.univ : Finset (Fin n)).powersetCard (ℓ - j)).card :=
          Finset.card_image_le
      _ = n.choose (ℓ - j) := by
          rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      _ ≤ n ^ (ℓ - j) := Nat.choose_le_pow n (ℓ - j)
  have hT2c : T2.card ≤ n ^ (ℓ - j) := by
    rw [hT2, Finset.card_product]
    have him : ((Finset.univ : Finset (Fin n)).image (fun z => blockSet ν (blk ν z))).card ≤ n :=
      Finset.card_image_le.trans (by rw [Finset.card_univ, Fintype.card_fin])
    by_cases hm0 : ℓ - j = 0
    · rw [hm0, Finset.powersetCard_zero]
      have : (({∅} : Finset (Finset (Fin n))).filter (fun E => i ∈ E)) = ∅ := by
        ext E
        simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false,
          not_and]
        rintro rfl
        exact Finset.notMem_empty i
      rw [this, Finset.card_empty, mul_zero]
      exact Nat.zero_le _
    · have h1 := card_contain i (ℓ - j) (by omega)
      calc _ ≤ n * n ^ (ℓ - j - 1) := Nat.mul_le_mul him h1
        _ = n ^ (ℓ - j) := by
            rw [← pow_succ']
            congr 1
            omega
  calc ((Dom h k ℓ j i).filter (fun x => tgt h k ℓ j x = y)).card ≤ (T1 ∪ T2).card := hc
    _ ≤ T1.card + T2.card := Finset.card_union_le _ _
    _ ≤ n ^ (ℓ - j) + n ^ (ℓ - j) := add_le_add hT1c hT2c
    _ = 2 * n ^ (ℓ - j) := by ring

lemma fiber_zero (hhl : IsHighlighted h) (hkc : h.2.card = k) (hℓ1 : 1 ≤ ℓ) (hℓk : ℓ ≤ k)
    (i : Fin n) (y : RelaxedIdx (fun ν : McollCirc h k (max 0 1) => id ν.1) q) :
    ((Dom h k ℓ 0 i).filter (fun x => tgt h k ℓ 0 x = y)).card ≤ n ^ (ℓ - 1) := by
  refine le_trans (Finset.card_le_card_of_injOn
    (fun x : (Σ _p : RelaxedIdx (fun μ : Mcoll h k ℓ => μ.1.1) q, Finset (Fin n)) =>
      x.1.1.1.2) ?_ ?_) (card_contain i ℓ hℓ1)
  · intro x hx
    simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_coe] at hx
    have hd := hx.1
    rw [Dom, Finset.mem_sigma, Finset.mem_filter, Finset.mem_powersetCard] at hd
    have hf := mcoll_mem_facts h k ℓ hhl hkc hℓ1 hℓk x.1.1.1 x.1.1.2
    simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_powersetCard]
    exact ⟨⟨Finset.subset_univ _, hf.2⟩, hd.1.2.1⟩
  · intro x₁ hx₁ x₂ hx₂ he
    simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_coe] at hx₁ hx₂
    have hd1 := hx₁.1
    have hd2 := hx₂.1
    rw [Dom, Finset.mem_sigma, Finset.mem_filter, Finset.mem_powersetCard] at hd1 hd2
    have hJ1 : x₁.2 = ∅ := Finset.card_eq_zero.mp hd1.2.2
    have hJ2 : x₂.2 = ∅ := Finset.card_eq_zero.mp hd2.2.2
    have he' : x₁.1.1.1.2 = x₂.1.1.1.2 := he
    exact tgt_inj h k ℓ hhl hkc hℓ1 hℓk 0 (by omega) i x₁ x₂ hx₁.1 hx₂.1
      (hx₁.2.trans hx₂.2.symm) (hJ1.trans hJ2.symm) (by rw [hJ1, hJ2, he'])

lemma fiber_le (hhl : IsHighlighted h) (hkc : h.2.card = k) (hℓ1 : 1 ≤ ℓ) (hℓk : ℓ ≤ k)
    (j : ℕ) (hjℓ : j ≤ ℓ) (i : Fin n)
    (y : RelaxedIdx (fun ν : McollCirc h k (max j 1) => id ν.1) q) :
    ((Dom h k ℓ j i).filter (fun x => tgt h k ℓ j x = y)).card ≤ 2 * n ^ (ℓ - max j 1) := by
  by_cases hj : j = 0
  · subst hj
    have := fiber_zero h k ℓ hhl hkc hℓ1 hℓk i y
    have e : ℓ - max 0 1 = ℓ - 1 := by norm_num
    rw [e]
    omega
  · have e : ℓ - max j 1 = ℓ - j := by rw [max_eq_left (by omega : 1 ≤ j)]
    rw [e]
    exact fiber_pos h k ℓ hhl hkc hℓ1 hℓk j (by omega) hjℓ i y

end Fibers

lemma sum_le_fiber {X Y : Type*} [Fintype Y] [DecidableEq Y] (s : Finset X) (g : X → Y)
    (F : Y → ℝ) (hF : ∀ y, 0 ≤ F y) (m : ℕ) (hm : ∀ y, (s.filter (fun x => g x = y)).card ≤ m) :
    ∑ x ∈ s, F (g x) ≤ m * ∑ y, F y := by
  rw [← Finset.sum_fiberwise s g (fun x => F (g x)), Finset.mul_sum]
  apply Finset.sum_le_sum
  intro y _
  rw [Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.mp hx).2]), Finset.sum_const,
    nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm y) (hF y)

/-! ### The per-slice core inequality -/

section Core

variable (h : HPart n) (k ℓ : ℕ)

lemma core_ineq (hhl : IsHighlighted h) (hkc : h.2.card = k) (hℓ1 : 1 ≤ ℓ) (hℓk : ℓ ≤ k)
    (α : Inp n q → ℂ) (i : Fin n) :
    ∑ μ : Mcoll h k ℓ, (if i ∈ μ.1.2 then ∑ τ : Quotient μ.1.1 → ZMod q,
        ‖∑ σ ∈ SsetL μ.1.1 {S | μ.1.2 ⊆ S} τ, α σ‖ ^ 2 else 0) ≤
      (2 : ℝ) ^ ℓ * ∑ j ∈ Finset.range (ℓ + 1), ((2 * n ^ (ℓ - max j 1) : ℕ) : ℝ) *
        ∑ y : RelaxedIdx (fun ν : McollCirc h k (max j 1) => id ν.1) q,
          ‖∑ σ ∈ Sset (id y.1.1) y.2, α σ‖ ^ 2 := by
  set G : ∀ j : ℕ, (Σ _p : RelaxedIdx (fun μ : Mcoll h k ℓ => μ.1.1) q, Finset (Fin n)) → ℝ :=
    fun j x => ‖∑ σ ∈ Sset (id (tgt h k ℓ j x).1.1) (tgt h k ℓ j x).2, α σ‖ ^ 2 with hG
  have hG0 : ∀ j x, 0 ≤ G j x := fun j x => sq_nonneg _
  -- per-pair bound
  have hper : ∀ p : RelaxedIdx (fun μ : Mcoll h k ℓ => μ.1.1) q,
      (if i ∈ p.1.1.2 then ‖∑ σ ∈ SsetL p.1.1.1 {S | p.1.1.2 ⊆ S} p.2, α σ‖ ^ 2 else 0) ≤
        (2 : ℝ) ^ ℓ * ∑ j ∈ Finset.range (ℓ + 1), ∑ J ∈ p.1.1.2.powersetCard j,
          (if i ∈ p.1.1.2 ∧ (j ≠ 0 ∨ vB h k ℓ p = 0) then G j ⟨p, J⟩ else 0) := by
    intro p
    have hRHS : 0 ≤ (2 : ℝ) ^ ℓ * ∑ j ∈ Finset.range (ℓ + 1), ∑ J ∈ p.1.1.2.powersetCard j,
        (if i ∈ p.1.1.2 ∧ (j ≠ 0 ∨ vB h k ℓ p = 0) then G j ⟨p, J⟩ else 0) := by
      apply mul_nonneg (by positivity)
      apply Finset.sum_nonneg
      intro j _
      apply Finset.sum_nonneg
      intro J _
      split_ifs
      · exact hG0 _ _
      · exact le_rfl
    by_cases hi : i ∈ p.1.1.2
    · rw [if_pos hi]
      have hf := mcoll_mem_facts h k ℓ hhl hkc hℓ1 hℓk p.1.1 p.1.2
      have hBne : p.1.1.2.Nonempty := ⟨i, hi⟩
      have hbp := beta_plus_le p.1.1.1 p.1.1.2 hf.1 hBne p.2 (vB h k ℓ p)
        (vB_spec h k ℓ p hf.1) α
      rw [hf.2, Finset.sum_powerset, hf.2] at hbp
      refine hbp.trans (le_of_eq ?_)
      congr 1
      refine Finset.sum_congr rfl (fun j hj => Finset.sum_congr rfl (fun J hJ => ?_))
      have hJm := Finset.mem_powersetCard.mp hJ
      have hJne : J.Nonempty ↔ j ≠ 0 := by
        rw [← Finset.card_pos, hJm.2]
        omega
      by_cases hc : j ≠ 0 ∨ vB h k ℓ p = 0
      · have hc' : J.Nonempty ∨ vB h k ℓ p = 0 := by
          rcases hc with hc | hc
          · exact Or.inl (hJne.mpr hc)
          · exact Or.inr hc
        rw [if_pos hc', if_pos ⟨hi, hc⟩]
        have hxD : (⟨p, J⟩ : Σ _p : RelaxedIdx (fun μ : Mcoll h k ℓ => μ.1.1) q,
            Finset (Fin n)) ∈ Dom h k ℓ j i := by
          rw [Dom, Finset.mem_sigma, Finset.mem_filter]
          exact ⟨⟨Finset.mem_univ _, hi, hc⟩, hJ⟩
        have hm := dom_mem h k ℓ hhl hkc hℓ1 hℓk j (by have := Finset.mem_range.mp hj; omega)
          i _ hxD
        simp only [hG]
        rw [tgt_of_mem h k ℓ j _ hm]
        rfl
      · have hc' : ¬ (J.Nonempty ∨ vB h k ℓ p = 0) := by
          rintro (h1 | h1)
          · exact hc (Or.inl (hJne.mp h1))
          · exact hc (Or.inr h1)
        rw [if_neg hc', if_neg (fun h2 => hc h2.2)]
    · rw [if_neg hi]
      exact hRHS
  -- sum over the pairs
  have hLHS : ∑ μ : Mcoll h k ℓ, (if i ∈ μ.1.2 then ∑ τ : Quotient μ.1.1 → ZMod q,
        ‖∑ σ ∈ SsetL μ.1.1 {S | μ.1.2 ⊆ S} τ, α σ‖ ^ 2 else 0) =
      ∑ p : RelaxedIdx (fun μ : Mcoll h k ℓ => μ.1.1) q,
        (if i ∈ p.1.1.2 then ‖∑ σ ∈ SsetL p.1.1.1 {S | p.1.1.2 ⊆ S} p.2, α σ‖ ^ 2 else 0) := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl (fun μ _ => ?_)
    split_ifs <;> simp
  have hdom : ∀ j, ∑ p : RelaxedIdx (fun μ : Mcoll h k ℓ => μ.1.1) q,
      ∑ J ∈ p.1.1.2.powersetCard j,
        (if i ∈ p.1.1.2 ∧ (j ≠ 0 ∨ vB h k ℓ p = 0) then G j ⟨p, J⟩ else 0) =
      ∑ x ∈ Dom h k ℓ j i, G j x := by
    intro j
    rw [Dom, Finset.sum_sigma, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    split_ifs with hc
    · rfl
    · simp
  have hfib : ∀ j ∈ Finset.range (ℓ + 1), ∑ x ∈ Dom h k ℓ j i, G j x ≤
      ((2 * n ^ (ℓ - max j 1) : ℕ) : ℝ) *
        ∑ y : RelaxedIdx (fun ν : McollCirc h k (max j 1) => id ν.1) q,
          ‖∑ σ ∈ Sset (id y.1.1) y.2, α σ‖ ^ 2 := by
    intro j hj
    have hjℓ : j ≤ ℓ := by have := Finset.mem_range.mp hj; omega
    exact sum_le_fiber (Dom h k ℓ j i) (tgt h k ℓ j)
      (fun y => ‖∑ σ ∈ Sset (id y.1.1) y.2, α σ‖ ^ 2) (fun _ => sq_nonneg _) _
      (fun y => fiber_le h k ℓ hhl hkc hℓ1 hℓk j hjℓ i y)
  rw [hLHS]
  calc ∑ p : RelaxedIdx (fun μ : Mcoll h k ℓ => μ.1.1) q,
        (if i ∈ p.1.1.2 then ‖∑ σ ∈ SsetL p.1.1.1 {S | p.1.1.2 ⊆ S} p.2, α σ‖ ^ 2 else 0)
      ≤ ∑ p : RelaxedIdx (fun μ : Mcoll h k ℓ => μ.1.1) q,
        (2 : ℝ) ^ ℓ * ∑ j ∈ Finset.range (ℓ + 1), ∑ J ∈ p.1.1.2.powersetCard j,
          (if i ∈ p.1.1.2 ∧ (j ≠ 0 ∨ vB h k ℓ p = 0) then G j ⟨p, J⟩ else 0) :=
        Finset.sum_le_sum (fun p _ => hper p)
    _ = (2 : ℝ) ^ ℓ * ∑ j ∈ Finset.range (ℓ + 1), ∑ x ∈ Dom h k ℓ j i, G j x := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        exact Finset.sum_congr rfl (fun j _ => hdom j)
    _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Finset.sum_le_sum hfib

end Core

/-! ### Per-slice bound and the growth of the collections -/

section Final

variable (h : HPart n) (k ℓ : ℕ)

lemma slice_ineq (hhl : IsHighlighted h) (hkc : h.2.card = k) (hℓ1 : 1 ≤ ℓ) (hℓk : ℓ ≤ k)
    (φ : EuclideanSpace ℂ (Inp n q)) (i : Fin n) :
    ∑ μ : Mcoll h k ℓ, (if i ∈ μ.1.2 then ∑ z : Quotient μ.1.1 → ZMod q,
        ‖app ((hlUniform (q := q) (Mcoll h k ℓ)).knowOp (hlKS (Mcoll h k ℓ))) φ ⟨μ, z⟩‖ ^ 2
        else 0) ≤
      (1 / ((Mcoll h k ℓ).card : ℝ)) * ((2 : ℝ) ^ ℓ * ∑ j ∈ Finset.range (ℓ + 1),
        ((2 * n ^ (ℓ - max j 1) : ℕ) : ℝ) * (((McollCirc h k (max j 1)).card : ℝ) *
          ‖app (plainUniform (q := q) (McollCirc h k (max j 1))).Ups φ‖ ^ 2)) := by
  set α : Inp n q → ℂ := fun σ => ∑ y, star (KDistinctLB.fourier σ y) * φ y with hαdef
  have hφe : φ = ∑ σ, α σ • KDistinctLB.fourier σ := fourier_expand φ
  have hMpos : (0 : ℝ) < (Mcoll h k ℓ).card := by
    have hmem : hier h k ℓ ∈ Mcoll h k ℓ := mem_horbit.mpr ⟨1, permHPart_one _⟩
    exact_mod_cast Finset.card_pos.mpr ⟨_, hmem⟩
  have hcM : (0 : ℝ) < 1 / ((Mcoll h k ℓ).card : ℝ) := one_div_pos.mpr hMpos
  have hb : ∀ μ : Mcoll h k ℓ, ∑ z : Quotient μ.1.1 → ZMod q,
      ‖app ((hlUniform (q := q) (Mcoll h k ℓ)).knowOp (hlKS (Mcoll h k ℓ)))
        (∑ σ, α σ • KDistinctLB.fourier σ) ⟨μ, z⟩‖ ^ 2 =
      1 / ((Mcoll h k ℓ).card : ℝ) * ∑ τ : Quotient μ.1.1 → ZMod q,
        ‖∑ σ ∈ SsetL μ.1.1 {S | μ.1.2 ⊆ S} τ, α σ‖ ^ 2 :=
    fun μ => block_knowOp (fun μ : Mcoll h k ℓ => μ.1.1) _ (fun μ ρ => μ.1.2 = ρ) hcM
      (hlKS (Mcoll h k ℓ)) α μ
  have hups : ∀ j : ℕ, ∑ y : RelaxedIdx (fun ν : McollCirc h k (max j 1) => id ν.1) q,
      ‖∑ σ ∈ Sset (id y.1.1) y.2, α σ‖ ^ 2 =
      ((McollCirc h k (max j 1)).card : ℝ) *
        ‖app (plainUniform (q := q) (McollCirc h k (max j 1))).Ups φ‖ ^ 2 := by
    intro j
    have hne : 0 < (McollCirc h k (max j 1)).card :=
      Finset.card_pos.mpr ⟨_, mem_orbit_self (unhighlight (hier h k (max j 1)))⟩
    have hneR : (0 : ℝ) < (McollCirc h k (max j 1)).card := by exact_mod_cast hne
    have hcC : (0 : ℝ) < 1 / ((McollCirc h k (max j 1)).card : ℝ) := one_div_pos.mpr hneR
    have hbu : ∀ ν : McollCirc h k (max j 1), ∑ z : Quotient (id ν.1) → ZMod q,
        ‖app (plainUniform (q := q) (McollCirc h k (max j 1))).Ups
          (∑ σ, α σ • KDistinctLB.fourier σ) ⟨ν, z⟩‖ ^ 2 =
        1 / ((McollCirc h k (max j 1)).card : ℝ) * ∑ τ : Quotient (id ν.1) → ZMod q,
          ‖∑ σ ∈ Sset (id ν.1) τ, α σ‖ ^ 2 :=
      fun ν => block_Ups (fun ν : McollCirc h k (max j 1) => id ν.1) _ (fun _ _ => False) hcC α ν
    have hnorm : ‖app (plainUniform (q := q) (McollCirc h k (max j 1))).Ups φ‖ ^ 2 =
        1 / ((McollCirc h k (max j 1)).card : ℝ) *
          ∑ y : RelaxedIdx (fun ν : McollCirc h k (max j 1) => id ν.1) q,
            ‖∑ σ ∈ Sset (id y.1.1) y.2, α σ‖ ^ 2 := by
      rw [hφe, norm_sq_eq, Fintype.sum_sigma, Fintype.sum_sigma, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun ν _ => hbu ν)
    rw [hnorm, ← mul_assoc, mul_one_div_cancel hneR.ne', one_mul]
  calc ∑ μ : Mcoll h k ℓ, (if i ∈ μ.1.2 then ∑ z : Quotient μ.1.1 → ZMod q,
        ‖app ((hlUniform (q := q) (Mcoll h k ℓ)).knowOp (hlKS (Mcoll h k ℓ))) φ ⟨μ, z⟩‖ ^ 2
        else 0)
      = 1 / ((Mcoll h k ℓ).card : ℝ) * ∑ μ : Mcoll h k ℓ, (if i ∈ μ.1.2 then
          ∑ τ : Quotient μ.1.1 → ZMod q, ‖∑ σ ∈ SsetL μ.1.1 {S | μ.1.2 ⊆ S} τ, α σ‖ ^ 2
          else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun μ _ => ?_)
        split_ifs
        · rw [hφe, hb μ]
        · rw [mul_zero]
    _ ≤ 1 / ((Mcoll h k ℓ).card : ℝ) * ((2 : ℝ) ^ ℓ * ∑ j ∈ Finset.range (ℓ + 1),
          ((2 * n ^ (ℓ - max j 1) : ℕ) : ℝ) *
            ∑ y : RelaxedIdx (fun ν : McollCirc h k (max j 1) => id ν.1) q,
              ‖∑ σ ∈ Sset (id y.1.1) y.2, α σ‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (core_ineq h k ℓ hhl hkc hℓ1 hℓk α i) hcM.le
    _ = _ := by
        simp only [hups]

lemma mcoll_growth (k : ℕ) (c₀ c : ℝ)
    (h65 : ∀ (n : ℕ) (h : HPart n), IsKDistBase k c₀ h → ∀ ℓ, 1 ≤ ℓ → ℓ ≤ k - 1 →
      c * n * (Mcoll h k ℓ).card ≤ (Mcoll h k (ℓ + 1)).card ∧
        c * n * (McollCirc h k ℓ).card ≤ (Mcoll h k ℓ).card)
    (hb : IsKDistBase k c₀ h) (hc : 0 ≤ c) (j : ℕ) (hj1 : 1 ≤ j) :
    ∀ d, j + d ≤ k - 1 → (c * n) ^ d * (c * n * (McollCirc h k j).card) ≤ (Mcoll h k (j + d)).card := by
  intro d
  induction d with
  | zero =>
    intro hd
    simp only [pow_zero, one_mul, add_zero]
    exact (h65 n h hb j hj1 (by omega)).2
  | succ d ih =>
    intro hd
    have h1 := ih (by omega)
    have h2 := (h65 n h hb (j + d) (by omega) (by omega)).1
    have hcn : 0 ≤ c * n := mul_nonneg hc (Nat.cast_nonneg _)
    calc (c * n) ^ (d + 1) * (c * n * (McollCirc h k j).card)
        = c * n * ((c * n) ^ d * (c * n * (McollCirc h k j).card)) := by ring
      _ ≤ c * n * (Mcoll h k (j + d)).card := mul_le_mul_of_nonneg_left h1 hcn
      _ ≤ (Mcoll h k (j + d + 1)).card := h2

end Final

lemma per_j_bound (c' c : ℝ) (hc' : 0 < c') (hc'1 : c' ≤ 1) (hcc : c' ≤ c) (k ℓ j n : ℕ)
    (hjk : ℓ - j + 1 ≤ k) (hn : (0 : ℝ) < n) (Mc Mo : ℝ) (hMo : 0 ≤ Mo)
    (hg : (c * n) ^ (ℓ - j) * (c * n * Mo) ≤ Mc) :
    (2 * (n : ℝ) ^ (ℓ - j)) * Mo ≤ (2 / c' ^ k) * (Mc / n) := by
  have hpow : c' ^ k ≤ c ^ (ℓ - j + 1) := by
    calc c' ^ k ≤ c' ^ (ℓ - j + 1) := pow_le_pow_of_le_one hc'.le hc'1 hjk
      _ ≤ c ^ (ℓ - j + 1) := pow_le_pow_left₀ hc'.le hcc _
  have h1 : c' ^ k * ((n : ℝ) ^ (ℓ - j) * n * Mo) ≤ Mc := by
    calc c' ^ k * ((n : ℝ) ^ (ℓ - j) * n * Mo) ≤ c ^ (ℓ - j + 1) * ((n : ℝ) ^ (ℓ - j) * n * Mo) :=
          mul_le_mul_of_nonneg_right hpow (by positivity)
      _ = (c * n) ^ (ℓ - j) * (c * n * Mo) := by ring
      _ ≤ Mc := hg
  have hck : 0 < c' ^ k := by positivity
  rw [show (2 / c' ^ k) * (Mc / n) = 2 * Mc / (c' ^ k * n) by field_simp,
    le_div_iff₀ (by positivity)]
  have e : (2 * (n : ℝ) ^ (ℓ - j)) * Mo * (c' ^ k * n) =
      2 * (c' ^ k * ((n : ℝ) ^ (ℓ - j) * n * Mo)) := by ring
  rw [e]
  linarith

end KD614

open KD614 in
/-- **Lemma 6.14** (arXiv:2604.05133v2, p. 42). -/
theorem solution :
    ∀ (k : ℕ), 2 ≤ k → ∀ c₀ : ℝ, 0 < c₀ → ∃ C : ℝ, 0 < C ∧
      ∀ (n q : ℕ) [NeZero q], ∀ (h : HPart n), IsKDistBase k c₀ h →
      ∀ ℓ, 2 ≤ ℓ → ℓ ≤ k - 1 →
      ∀ (W : Type u) [Fintype W] [DecidableEq W] (R : Type v) [Fintype R]
        (A : QueryAlg n q W R) (t : ℕ),
        ‖app (Xi (q := q) (Mcoll h k ℓ) W)
            (app (liftA ((hlUniform (q := q) (Mcoll h k ℓ)).knowOp (hlKS (Mcoll h k ℓ))))
              (A.psi' t))‖ ≤ C / Real.sqrt n := by
  intro k hk c₀ hc₀
  obtain ⟨c, hc, h65⟩ := claim_6_5 k hk c₀ hc₀
  set c' : ℝ := min c 1 with hc'def
  have hc' : 0 < c' := lt_min hc one_pos
  have hc'1 : c' ≤ 1 := min_le_right _ _
  have hcc : c' ≤ c := min_le_left _ _
  set Cst : ℝ := (2 : ℝ) ^ k * (k * (2 / c' ^ k)) with hCst
  have hCst0 : 0 ≤ Cst := by positivity
  refine ⟨Real.sqrt Cst + 1, by positivity, ?_⟩
  intro n q _ h hbase ℓ hℓ2 hℓk W _ _ R _ A0 t
  rw [← retarget_psi' A0 t]
  set A := retarget A0 with hAdef
  have hbase' := hbase
  obtain ⟨hhl, hkc, _, _⟩ := hbase'
  have hkn : k ≤ n := by
    have h1 := Finset.card_le_univ h.2
    rw [hkc, Fintype.card_fin] at h1
    exact h1
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.mpr hnpos
  set ψ := A.psi' t with hψ
  set K := (hlUniform (q := q) (Mcoll h k ℓ)).knowOp (hlKS (Mcoll h k ℓ)) with hK
  set Mℓ : ℝ := ((Mcoll h k ℓ).card : ℝ) with hMℓ
  have hMpos : 0 < Mℓ := by
    have hmem : hier h k ℓ ∈ Mcoll h k ℓ := mem_horbit.mpr ⟨1, permHPart_one _⟩
    have h0 : 0 < (Mcoll h k ℓ).card := Finset.card_pos.mpr ⟨_, hmem⟩
    rw [hMℓ]
    exact_mod_cast h0
  set N : ℕ → Reg n q W → ℝ := fun j a =>
    ‖app (plainUniform (q := q) (McollCirc h k (max j 1))).Ups
      (WithLp.toLp 2 (fun x => ψ (x, a)))‖ ^ 2 with hN
  set m : ℕ → ℝ := fun j => ((2 * n ^ (ℓ - max j 1) : ℕ) : ℝ) with hm
  set Co : ℕ → ℝ := fun j => ((McollCirc h k (max j 1)).card : ℝ) with hCo
  -- the slices
  have hsum : ‖app (Xi (q := q) (Mcoll h k ℓ) W) (app (liftA K) ψ)‖ ^ 2 ≤
      ∑ a : Reg n q W, 1 / Mℓ * ((2 : ℝ) ^ ℓ * ∑ j ∈ Finset.range (ℓ + 1),
        m j * (Co j * N j a)) := by
    rw [norm_Xi_sq]
    exact Finset.sum_le_sum (fun a _ =>
      slice_ineq h k ℓ hhl hkc (by omega) (by omega) (WithLp.toLp 2 (fun x => ψ (x, a))) a.1.1)
  have hexch : ∑ a : Reg n q W, 1 / Mℓ * ((2 : ℝ) ^ ℓ * ∑ j ∈ Finset.range (ℓ + 1),
        m j * (Co j * N j a)) =
      1 / Mℓ * ((2 : ℝ) ^ ℓ * ∑ j ∈ Finset.range (ℓ + 1), m j * (Co j * ∑ a, N j a)) := by
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    congr 2
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.mul_sum, Finset.mul_sum]
  -- the plain collections have unit-norm states (Eq. (3.30))
  have hone : ∀ j, ∑ a, N j a = 1 := by
    intro j
    have hne : (McollCirc h k (max j 1)).Nonempty :=
      ⟨_, mem_orbit_self (unhighlight (hier h k (max j 1)))⟩
    obtain ⟨hd1, hd2⟩ := relaxedUniform_dist (q := q) (McollCirc h k (max j 1)) id
      (fun _ _ => False) hne
    have h330 := (eq_3_30 (plainUniform (q := q) (McollCirc h k (max j 1))) hd1 hd2 A
      ⟨_, mem_orbit_self (unhighlight (hier h k (max j 1)))⟩ t).2.2.1
    simp only [hN]
    rw [← norm_liftA_sq', h330, one_pow]
  -- the counting of collections (Claim 6.5)
  have hj : ∀ j ∈ Finset.range (ℓ + 1), m j * (Co j * 1) ≤ (2 / c' ^ k) * (Mℓ / n) := by
    intro j hjr
    have hjℓ : j ≤ ℓ := by have := Finset.mem_range.mp hjr; omega
    set j' := max j 1 with hj'
    have hj'1 : 1 ≤ j' := le_max_right _ _
    have hj'ℓ : j' ≤ ℓ := max_le hjℓ (by omega)
    have hg := mcoll_growth h k c₀ c h65 hbase hc.le j' hj'1 (ℓ - j') (by omega)
    rw [show j' + (ℓ - j') = ℓ by omega] at hg
    have := per_j_bound c' c hc' hc'1 hcc k ℓ j' n (by omega) hnpos Mℓ (Co j)
      (Nat.cast_nonneg _) hg
    simp only [hm, mul_one]
    push_cast
    exact this
  have htot : ‖app (Xi (q := q) (Mcoll h k ℓ) W) (app (liftA K) ψ)‖ ^ 2 ≤ Cst / n := by
    refine hsum.trans ?_
    rw [hexch]
    simp only [hone]
    have hs : ∑ j ∈ Finset.range (ℓ + 1), m j * (Co j * 1) ≤
        (ℓ + 1 : ℝ) * ((2 / c' ^ k) * (Mℓ / n)) := by
      calc ∑ j ∈ Finset.range (ℓ + 1), m j * (Co j * 1)
          ≤ ∑ _j ∈ Finset.range (ℓ + 1), (2 / c' ^ k) * (Mℓ / n) := Finset.sum_le_sum hj
        _ = (ℓ + 1 : ℝ) * ((2 / c' ^ k) * (Mℓ / n)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            push_cast
            ring
    have h2 : (2 : ℝ) ^ ℓ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
    have h3 : (ℓ + 1 : ℝ) ≤ k := by
      have : ℓ + 1 ≤ k := by omega
      exact_mod_cast this
    have hA0 : 0 ≤ (2 / c' ^ k) := by positivity
    calc 1 / Mℓ * ((2 : ℝ) ^ ℓ * ∑ j ∈ Finset.range (ℓ + 1), m j * (Co j * 1))
        ≤ 1 / Mℓ * ((2 : ℝ) ^ ℓ * ((ℓ + 1 : ℝ) * ((2 / c' ^ k) * (Mℓ / n)))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_left hs (by positivity)
      _ = (2 : ℝ) ^ ℓ * ((ℓ + 1 : ℝ) * (2 / c' ^ k)) / n := by
          field_simp
      _ ≤ (2 : ℝ) ^ k * ((k : ℝ) * (2 / c' ^ k)) / n := by
          apply div_le_div_of_nonneg_right _ hnpos.le
          apply mul_le_mul h2 (mul_le_mul_of_nonneg_right h3 hA0) (by positivity)
            (by positivity)
      _ = Cst / n := by rw [hCst]
  -- conclude
  have hZ0 : 0 ≤ Real.sqrt Cst / Real.sqrt n := by positivity
  have hsq : ‖app (Xi (q := q) (Mcoll h k ℓ) W) (app (liftA K) ψ)‖ ^ 2 ≤
      (Real.sqrt Cst / Real.sqrt n) ^ 2 := by
    rw [div_pow, Real.sq_sqrt hCst0, Real.sq_sqrt hnpos.le]
    exact htot
  have hle := (pow_le_pow_iff_left₀ (norm_nonneg _) hZ0 two_ne_zero).mp hsq
  refine hle.trans ?_
  apply div_le_div_of_nonneg_right _ hsn.le
  linarith
