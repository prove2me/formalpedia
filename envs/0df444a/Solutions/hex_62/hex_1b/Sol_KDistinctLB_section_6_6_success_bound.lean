-- Prove2me | solution 1 for KDistinctLB.section_6_6_success_bound
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T06:50:02.96854+00:00
-- url     : https://prove2.me/submissions/01ec8e8b-af95-45de-9714-127c5d3cc142

import Mathlib
import Definitions.hex_66.hex_c4.Def_KDistinctLB_QueryModel
import Definitions.hex_4e.hex_f5.Def_KDistinctLB_HiddenProblem
import Definitions.hex_84.hex_09.Def_KDistinctLB_Knowledge
import Definitions.hex_98.hex_ca.Def_KDistinctLB_Partitions
import Definitions.hex_31.hex_02.Def_KDistinctLB_Highlighted
import Theorems.hex_36.hex_20.Thm_KDistinctLB_lemma_3_18
import Theorems.hex_1a.hex_3e.Thm_KDistinctLB_theorem_5_4
import Theorems.hex_ad.hex_e4.Thm_KDistinctLB_theorem_6_15

open Classical

universe u v w

open KDistinctLB

namespace KD66

variable {n q : ℕ} [NeZero q]

lemma app_apply {ι κ : Type*} [Fintype ι] (K : Matrix κ ι ℂ) (v : EuclideanSpace ℂ ι) (k : κ) :
    app K v k = ∑ i, K k i * v i := by
  simp [app, Matrix.mulVec, dotProduct]

lemma norm_sq_eq {ι : Type*} [Fintype ι] (v : EuclideanSpace ℂ ι) :
    ‖v‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _))]

lemma Mrho_contr {M I R : Type*} [Fintype M] [Fintype I] [Fintype R]
    (P : HiddenProblem n q M I R) (ρ : R) (v : EuclideanSpace ℂ I) :
    ‖app (P.Mrho ρ) v‖ ≤ ‖v‖ := by
  have h : ∀ j, ‖app (P.Mrho ρ) v j‖ ≤ ‖v j‖ := by
    intro j
    rw [app_apply]
    simp only [HiddenProblem.Mrho, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single j]
    · rw [if_pos rfl]
      split_ifs <;> simp
    · intro b _ hb
      rw [if_neg (Ne.symm hb), zero_mul]
    · simp
  have h2 : ‖app (P.Mrho ρ) v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [norm_sq_eq, norm_sq_eq]
    exact Finset.sum_le_sum (fun j _ => pow_le_pow_left₀ (norm_nonneg _) (h j) 2)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by norm_num)).mp h2

lemma kEqKS_isKS (k : ℕ) (hk : 1 ≤ k) (μ₀ : Setoid (Fin n)) :
    IsKnowledgeSystem (kEqKS k (orbit μ₀)) := by
  intro μ
  refine ⟨?_, ?_⟩
  · rintro ⟨B, hB⟩
    simp at hB
    omega
  · rintro S S' hSS' ⟨B, hB⟩
    exact ⟨B, hB.trans (Finset.card_le_card (Finset.filter_subset_filter _ hSS'))⟩

/-! ### The empty knowledge system: success probability at most one -/

lemma empty_isKS {M : Type*} : IsKnowledgeSystem (fun _ : M => (∅ : Set (Finset (Fin n)))) := by
  intro μ
  exact ⟨by simp, fun S S' _ h => h⟩

lemma knowOp_empty {M I R : Type*} [Fintype M] [Fintype I] [Fintype R]
    (P : HiddenProblem n q M I R) :
    P.knowOp (fun _ : M => (∅ : Set (Finset (Fin n)))) = 0 := by
  ext j x
  have hT : ∀ μ, (P.knowOpT (fun _ : M => (∅ : Set (Finset (Fin n)))) μ) j x =
      ∑ y, P.UpsT μ j y * fourierProj (q := q) (∅ : Set (Finset (Fin n))) y x := fun μ => rfl
  have h0 : ∀ y, fourierProj (q := q) (∅ : Set (Finset (Fin n))) y x = 0 := by
    intro y
    simp [fourierProj]
  simp only [HiddenProblem.knowOp, Matrix.sum_apply, Matrix.smul_apply, hT, h0, mul_zero,
    Finset.sum_const_zero, smul_zero, Matrix.zero_apply]

lemma successProb_le_one {M I R W : Type*} [Fintype M] [Fintype I] [Fintype R] [Fintype W]
    [DecidableEq W] (P : HiddenProblem n q M I R) (hP : P.IsDistribution)
    (A : QueryAlg n q W R) (T : ℕ) : P.successProb A T ≤ 1 := by
  have hac : P.IsACSub 1
      (Submodule.map (Matrix.toEuclideanLin
        (P.knowOp (Lminus (fun _ : M => (∅ : Set (Finset (Fin n))))))) (Xle n q T)) := by
    intro v _ ρ
    rw [one_mul]
    exact Mrho_contr _ ρ v
  have hδ : ‖app (liftA (P.knowOp (fun _ : M => (∅ : Set (Finset (Fin n)))))) (A.psi' T)‖ ≤ 0 := by
    rw [knowOp_empty]
    simp [app, liftA]
  have := lemma_3_18 P hP (fun _ : M => (∅ : Set (Finset (Fin n)))) empty_isKS A T 1 0
    zero_le_one hac hδ
  simpa using this

/-! ### Uniform problems -/

lemma knowOp_apply {M I R : Type*} [Fintype M] [Fintype I] [Fintype R]
    (P : HiddenProblem n q M I R) (hpos : ∀ μ, 0 < P.typeProb μ)
    (L : M → Set (Finset (Fin n))) (j : I) (x : Inp n q) :
    P.knowOp L j x = ((Real.sqrt ((q : ℝ) ^ n * P.prob j) : ℝ) : ℂ) *
      fourierProj (L (P.typ j)) (P.str j) x := by
  have hT : ∀ μ, (P.knowOpT L μ) j x = ∑ y, P.UpsT μ j y * fourierProj (L μ) y x :=
    fun μ => rfl
  simp only [HiddenProblem.knowOp, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hT]
  rw [Finset.sum_eq_single (P.typ j)]
  · rw [Finset.sum_eq_single (P.str j)]
    · simp only [HiddenProblem.UpsT, and_self, if_true]
      rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.sqrt_mul (hpos _).le,
        mul_div_cancel₀ _ (hpos _).ne']
    · intro y _ hy
      simp only [HiddenProblem.UpsT, true_and, if_neg (Ne.symm hy), zero_mul]
    · simp
  · intro μ _ hμ
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero (fun y _ => ?_))
    simp only [HiddenProblem.UpsT, if_neg (fun h : P.typ j = μ ∧ _ => hμ h.1.symm), zero_mul]
  · simp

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

/-! ### Partitions with a unique `k`-block and their permutations -/

/-- The union of the blocks of size at least `k`; for a `k`-distinct partition, its `k`-block. -/
noncomputable def kBlock (k : ℕ) (μ : Setoid (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun x => k ≤ blockSize μ (blk μ x)

lemma blk_perm_iff (π : Equiv.Perm (Fin n)) (μ : Setoid (Fin n)) (x y : Fin n) :
    blk (permPart π μ) x = blk (permPart π μ) y ↔ blk μ (π.symm x) = blk μ (π.symm y) := by
  constructor
  · intro h
    have h1 : (permPart π μ) x y := Quotient.exact h
    unfold permPart at h1
    rw [Setoid.comap_rel] at h1
    exact Quotient.sound h1
  · intro h
    have h1 : μ (π.symm x) (π.symm y) := Quotient.exact h
    apply Quotient.sound
    show (permPart π μ) x y
    unfold permPart
    rw [Setoid.comap_rel]
    exact h1

lemma blockSet_perm (π : Equiv.Perm (Fin n)) (μ : Setoid (Fin n)) (x : Fin n) :
    blockSet (permPart π μ) (blk (permPart π μ) x) =
      (blockSet μ (blk μ (π.symm x))).map π.toEmbedding := by
  ext y
  simp only [blockSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv,
    blk_perm_iff]

lemma blockSize_perm (π : Equiv.Perm (Fin n)) (μ : Setoid (Fin n)) (x : Fin n) :
    blockSize (permPart π μ) (blk (permPart π μ) x) = blockSize μ (blk μ (π.symm x)) := by
  unfold blockSize
  rw [blockSet_perm, Finset.card_map]

lemma kBlock_perm (k : ℕ) (π : Equiv.Perm (Fin n)) (μ : Setoid (Fin n)) :
    kBlock k (permPart π μ) = (kBlock k μ).map π.toEmbedding := by
  ext y
  simp only [kBlock, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv,
    blockSize_perm]

lemma isKDistinctPart_perm (k : ℕ) (π : Equiv.Perm (Fin n)) (μ : Setoid (Fin n))
    (hμ : IsKDistinctPart k μ) : IsKDistinctPart k (permPart π μ) := by
  obtain ⟨b₀, hb₀, hb₀'⟩ := hμ
  obtain ⟨x₀, hx₀⟩ := Quotient.exists_rep b₀
  refine ⟨blk (permPart π μ) (π x₀), ?_, ?_⟩
  · rw [blockSize_perm, Equiv.symm_apply_apply]
    rw [← hx₀] at hb₀
    exact hb₀
  · intro b hb
    obtain ⟨y, hy⟩ := Quotient.exists_rep b
    rw [← hy]
    show blockSize (permPart π μ) (blk (permPart π μ) y) < k
    rw [blockSize_perm]
    apply hb₀'
    intro heq
    apply hb
    rw [← hy]
    show blk (permPart π μ) y = blk (permPart π μ) (π x₀)
    rw [blk_perm_iff, Equiv.symm_apply_apply, heq, ← hx₀]

lemma kBlock_eq (k : ℕ) (μ : Setoid (Fin n)) (b₀ : Quotient μ) (hb₀ : blockSize μ b₀ = k)
    (hb₀' : ∀ b, b ≠ b₀ → blockSize μ b < k) : kBlock k μ = blockSet μ b₀ := by
  ext x
  simp only [kBlock, blockSet, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hx
    by_contra hne
    have := hb₀' _ hne
    omega
  · intro hx
    rw [hx, hb₀]

lemma kEqL_iff (k : ℕ) (μ : Setoid (Fin n)) (b₀ : Quotient μ) (hb₀ : blockSize μ b₀ = k)
    (hb₀' : ∀ b, b ≠ b₀ → blockSize μ b < k) (S : Finset (Fin n)) :
    S ∈ kEqL k μ ↔ blockSet μ b₀ ⊆ S := by
  constructor
  · rintro ⟨b, hb⟩
    have hsub : S.filter (fun i => blk μ i = b) ⊆ blockSet μ b := by
      intro i hi
      simp only [Finset.mem_filter] at hi
      simp only [blockSet, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hi.2
    by_cases hbb : b = b₀
    · subst hbb
      have hcard : (blockSet μ b).card ≤ (S.filter (fun i => blk μ i = b)).card := by
        unfold blockSize at hb₀
        omega
      have heq := Finset.eq_of_subset_of_card_le hsub hcard
      intro i hi
      rw [← heq] at hi
      exact (Finset.mem_filter.mp hi).1
    · have h1 := hb₀' b hbb
      have h2 := Finset.card_le_card hsub
      unfold blockSize at h1
      omega
  · intro hS
    refine ⟨b₀, ?_⟩
    have hsub : blockSet μ b₀ ⊆ S.filter (fun i => blk μ i = b₀) := by
      intro i hi
      refine Finset.mem_filter.mpr ⟨hS hi, ?_⟩
      simp only [blockSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact hi
    have := Finset.card_le_card hsub
    unfold blockSize at hb₀
    omega

lemma kEqL_iff' (k : ℕ) (μ : Setoid (Fin n)) (hμ : IsKDistinctPart k μ) (S : Finset (Fin n)) :
    S ∈ kEqL k μ ↔ kBlock k μ ⊆ S := by
  obtain ⟨b₀, hb₀, hb₀'⟩ := hμ
  rw [kBlock_eq k μ b₀ hb₀ hb₀']
  exact kEqL_iff k μ b₀ hb₀ hb₀' S

lemma blockSet_ne_of_ne (μ : Setoid (Fin n)) (b b' : Quotient μ) (h : b ≠ b') :
    blockSet μ b ≠ blockSet μ b' := by
  intro heq
  obtain ⟨y, hy⟩ := Quotient.exists_rep b
  have hyb : y ∈ blockSet μ b := by
    simp only [blockSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hy
  rw [heq] at hyb
  simp only [blockSet, Finset.mem_filter, Finset.mem_univ, true_and] at hyb
  exact h (hy.symm.trans hyb)

/-- The data of Section 6.1: `μ_k` is `k`-distinct and the highlighted block is `kBlock`. -/
lemma base_facts (k : ℕ) (c₀ : ℝ) (h : HPart n) (hb : IsKDistBase k c₀ h) :
    IsKDistinctPart k h.1 ∧ h.2 = kBlock k h.1 := by
  obtain ⟨⟨b₀, hb₀⟩, hcard, hother, _⟩ := hb
  have hsz : blockSize h.1 b₀ = k := by
    unfold blockSize
    rw [← hb₀, hcard]
  have hlt : ∀ b, b ≠ b₀ → blockSize h.1 b < k := by
    intro b hne
    apply hother
    rw [hb₀]
    exact blockSet_ne_of_ne h.1 b b₀ hne
  exact ⟨⟨b₀, hsz, hlt⟩, by rw [kBlock_eq k h.1 b₀ hsz hlt, hb₀]⟩

/-! ### Transport between the plain and the highlighted `k`-Distinctness problems -/

section Transport

variable (k : ℕ) (h : HPart n) (hK : IsKDistinctPart k h.1) (hB : h.2 = kBlock k h.1)
include hK hB

lemma orbit_kpart (μ : Setoid (Fin n)) (hμ : μ ∈ orbit h.1) : IsKDistinctPart k μ := by
  simp only [orbit, Finset.mem_image, Finset.mem_univ, true_and] at hμ
  obtain ⟨π, rfl⟩ := hμ
  exact isKDistinctPart_perm k π h.1 hK

lemma mem_horbit_of (μ : orbit h.1) : (μ.1, kBlock k μ.1) ∈ horbit h := by
  obtain ⟨π, hπ⟩ := Finset.mem_image.mp μ.2
  simp only [horbit, Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨π, ?_⟩
  simp only [permHPart]
  rw [← hπ.2, kBlock_perm, ← hB]

omit hK hB in
lemma mem_orbit_of (μ' : horbit h) : μ'.1.1 ∈ orbit h.1 := by
  obtain ⟨π, hπ⟩ := Finset.mem_image.mp μ'.2
  simp only [orbit, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨π, by rw [← hπ.2]; rfl⟩

omit hK in
lemma kBlock_horbit (μ' : horbit h) : kBlock k μ'.1.1 = μ'.1.2 := by
  obtain ⟨π, hπ⟩ := Finset.mem_image.mp μ'.2
  rw [← hπ.2]
  simp only [permHPart]
  rw [kBlock_perm, ← hB]

noncomputable def eMap (μ : orbit h.1) : horbit h :=
  ⟨(μ.1, kBlock k μ.1), mem_horbit_of k h hK hB μ⟩

noncomputable def EMap (j : RelaxedIdx (fun μ : orbit h.1 => (id μ.1 : Setoid (Fin n))) q) :
    RelaxedIdx (fun μ : horbit h => μ.1.1) q := ⟨eMap k h hK hB j.1, j.2⟩

lemma eMap_bij : Function.Bijective (eMap k h hK hB) := by
  constructor
  · intro μ₁ μ₂ he
    apply Subtype.ext
    exact congrArg (fun x => x.1.1) he
  · intro μ'
    refine ⟨⟨μ'.1.1, mem_orbit_of h μ'⟩, ?_⟩
    apply Subtype.ext
    show (μ'.1.1, kBlock k μ'.1.1) = μ'.1
    rw [kBlock_horbit k h hB μ']

lemma EMap_bij : Function.Bijective (EMap (q := q) k h hK hB) := by
  constructor
  · rintro ⟨μ₁, z₁⟩ ⟨μ₂, z₂⟩ he
    have h1 : eMap k h hK hB μ₁ = eMap k h hK hB μ₂ := congrArg Sigma.fst he
    have hμ : μ₁ = μ₂ := (eMap_bij k h hK hB).1 h1
    subst hμ
    have h2 := (Sigma.mk.inj_iff.mp he).2
    have h3 : z₁ = z₂ := eq_of_heq h2
    rw [h3]
  · rintro ⟨μ', z'⟩
    refine ⟨⟨⟨μ'.1.1, mem_orbit_of h μ'⟩, z'⟩, ?_⟩
    have h1 : eMap k h hK hB ⟨μ'.1.1, mem_orbit_of h μ'⟩ = μ' := by
      apply Subtype.ext
      show (μ'.1.1, kBlock k μ'.1.1) = μ'.1
      rw [kBlock_horbit k h hB μ']
    exact Sigma.ext h1 HEq.rfl

lemma card_orbit_eq : (orbit h.1).card = (horbit h).card := by
  rw [← Fintype.card_coe, ← Fintype.card_coe]
  exact Fintype.card_of_bijective (eMap_bij k h hK hB)

lemma orbit_nonempty : (orbit h.1).Nonempty := ⟨h.1, by
  simp only [orbit, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨1, by
    unfold permPart
    ext x y
    simp only [Setoid.comap_rel]
    rfl⟩⟩

/-- The knowledge of the plain `k`-Distinctness problem equals that of the highlighted one. -/
lemma knowledge_transport {W : Type*} [Fintype W] [DecidableEq W]
    (ψ : EuclideanSpace ℂ (Inp n q × Reg n q W)) :
    ‖app (liftA ((kEqOrbit (q := q) k h.1).knowOp (kEqKS k (orbit h.1)))) ψ‖ =
      ‖app (liftA ((hlUniform (q := q) (horbit h)).knowOp (hlKS (horbit h)))) ψ‖ := by
  have hne1 : (orbit h.1).Nonempty := orbit_nonempty k h hK hB
  have hne2 : (horbit h).Nonempty := by
    rw [← Finset.card_pos, ← card_orbit_eq k h hK hB]
    exact hne1.card_pos
  have hpos1 : ∀ μ, 0 < (kEqOrbit (q := q) k h.1).typeProb μ :=
    (relaxedUniform_dist (q := q) (orbit h.1) id (kEqCorrect k) hne1).2
  have hpos2 : ∀ μ, 0 < (hlUniform (q := q) (horbit h)).typeProb μ := by
    intro μ
    rw [typeProb_hlUniform]
    exact one_div_pos.mpr (by exact_mod_cast hne2.card_pos)
  have hKo : ∀ (j : RelaxedIdx (fun μ : orbit h.1 => (id μ.1 : Setoid (Fin n))) q)
      (x : Inp n q),
      (hlUniform (q := q) (horbit h)).knowOp (hlKS (horbit h)) (EMap k h hK hB j) x =
      (kEqOrbit (q := q) k h.1).knowOp (kEqKS k (orbit h.1)) j x := by
    intro j x
    rw [knowOp_apply _ hpos2, knowOp_apply _ hpos1]
    have hprob : (hlUniform (q := q) (horbit h)).prob (EMap k h hK hB j) =
        (kEqOrbit (q := q) k h.1).prob j := by
      show 1 / ((horbit h).card : ℝ) / (q : ℝ) ^ numBlocks j.1.1 =
        1 / ((orbit h.1).card : ℝ) / (q : ℝ) ^ numBlocks j.1.1
      rw [card_orbit_eq k h hK hB]
    have hL : hlKS (horbit h) ((hlUniform (q := q) (horbit h)).typ (EMap k h hK hB j)) =
        kEqKS k (orbit h.1) ((kEqOrbit (q := q) k h.1).typ j) := by
      show {S | kBlock k j.1.1 ⊆ S} = kEqL k j.1.1
      have hj := orbit_kpart k h hK hB j.1.1 j.1.2
      ext S
      rw [Set.mem_setOf_eq, kEqL_iff' k j.1.1 hj]
    rw [hprob, hL]
    rfl
  have hco : ∀ {I : Type} [Fintype I] (K : Matrix I (Inp n q) ℂ) (j : I) (w : Reg n q W),
      app (liftA K) ψ (j, w) = ∑ x, K j x * ψ (x, w) := by
    intro I _ K j w
    rw [app_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.sum_eq_single w]
    · simp [liftA, Matrix.kroneckerMap_apply, Matrix.one_apply]
    · intro a' _ ha'
      simp [liftA, Matrix.kroneckerMap_apply, Matrix.one_apply, Ne.symm ha']
    · simp
  have h2 : ‖app (liftA ((kEqOrbit (q := q) k h.1).knowOp (kEqKS k (orbit h.1)))) ψ‖ ^ 2 =
      ‖app (liftA ((hlUniform (q := q) (horbit h)).knowOp (hlKS (horbit h)))) ψ‖ ^ 2 := by
    rw [norm_sq_eq, norm_sq_eq]
    refine Fintype.sum_bijective (fun p => (EMap k h hK hB p.1, p.2))
      ((EMap_bij k h hK hB).prodMap Function.bijective_id) _ _ ?_
    rintro ⟨j, w⟩
    simp only [hco, hKo]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h2

end Transport

lemma numBlocksOfSize_le (μ : Setoid (Fin n)) (ℓ : ℕ) : numBlocksOfSize μ ℓ ≤ n := by
  unfold numBlocksOfSize
  calc (Finset.univ.filter fun b : Quotient μ => blockSize μ b = ℓ).card
      ≤ (Finset.univ : Finset (Quotient μ)).card := Finset.card_filter_le _ _
    _ = Fintype.card (Quotient μ) := Finset.card_univ
    _ ≤ Fintype.card (Fin n) := Fintype.card_quotient_le _
    _ = n := Fintype.card_fin n

lemma arith_sq (y z : ℝ) : (y + z) ^ 2 ≤ 2 * y ^ 2 + 2 * z ^ 2 := by
  nlinarith [sq_nonneg (y - z)]

end KD66

open KD66 in
/-- **Unnumbered success bound** (arXiv:2604.05133v2, Section 6.6, p. 45). -/
theorem solution :
    ∀ (k : ℕ), 2 ≤ k → ∀ c₀ : ℝ, 0 < c₀ → ∃ C : ℝ, 0 < C ∧
      ∀ (n q : ℕ) [NeZero q], ∀ (h : HPart n), IsKDistBase k c₀ h →
      ∀ (W : Type u) [Fintype W] [DecidableEq W] (A : QueryAlg n q W (KSub n k)) (T : ℕ),
        (kEqOrbit (q := q) k h.1).successProb A T ≤
          C * (1 / (n : ℝ) +
            ((T : ℝ) ^ ((2 : ℝ) ^ k - 1) / (n : ℝ) ^ (3 * (2 : ℝ) ^ (k - 2) - 1)) ^
              (1 / (2 : ℝ) ^ (k - 2))) := by
  intro k hk c₀ hc₀
  obtain ⟨C54, hC54, h54⟩ := theorem_5_4 c₀ hc₀ k k hk
  obtain ⟨C615, hC615, h615⟩ := theorem_6_15.{u, 0} k hk c₀ hc₀
  set m : ℝ := (2 : ℝ) ^ (k - 2) with hm
  set a : ℝ := (2 : ℝ) ^ k - 1 with ha
  set b : ℝ := 3 * (2 : ℝ) ^ (k - 2) - 1 with hb
  have hmpos : 0 < m := by positivity
  set K0 : ℝ := (c₀ / 2) ^ (a / m) with hK0
  have hK0pos : 0 < K0 := by positivity
  refine ⟨2 * C54 ^ 2 + 2 * C615 ^ 2 + 1 / K0, by positivity, ?_⟩
  intro n q _ h hbase W _ _ A T
  obtain ⟨hKD, hBk⟩ := base_facts k c₀ h hbase
  -- basic facts on `n`
  have hkn : k ≤ n := by
    have h1 := Finset.card_le_univ h.2
    rw [hbase.2.1, Fintype.card_fin] at h1
    exact h1
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hnpos : (0 : ℝ) < n := by linarith
  have hsing : c₀ * n ≤ numBlocksOfSize h.1 1 := hbase.2.2.2 1 le_rfl (by omega)
  have hsingn : (numBlocksOfSize h.1 1 : ℝ) ≤ n := by exact_mod_cast numBlocksOfSize_le h.1 1
  -- the plain problem is a probability distribution
  have hne1 : (orbit h.1).Nonempty := orbit_nonempty k h hKD hBk
  have hdist : (kEqOrbit (q := q) k h.1).IsDistribution :=
    (relaxedUniform_dist (q := q) (orbit h.1) id (kEqCorrect k) hne1).1
  set X : ℝ := (T : ℝ) ^ a / (n : ℝ) ^ b with hX
  have hX0 : 0 ≤ X := div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (Real.rpow_nonneg hnpos.le _)
  set Y : ℝ := X ^ (1 / m) with hY
  have hY0 : 0 ≤ Y := Real.rpow_nonneg hX0 _
  have hn0 : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
  show (kEqOrbit (q := q) k h.1).successProb A T ≤
    (2 * C54 ^ 2 + 2 * C615 ^ 2 + 1 / K0) * (1 / (n : ℝ) + Y)
  by_cases hT : (T : ℝ) ≤ c₀ * n / 2
  · -- anti-concentration (Theorem 5.4)
    have hblk : ∀ B, blockSize h.1 B ≤ k := by
      intro B
      obtain ⟨b₀, hb₀, hb₀'⟩ := hKD
      by_cases hBb : B = b₀
      · rw [hBb, hb₀]
      · exact (hb₀' B hBb).le
    have hac : (kEqOrbit (q := q) k h.1).IsACSub (C54 / Real.sqrt n)
        (Submodule.map (Matrix.toEuclideanLin
          ((kEqOrbit (q := q) k h.1).knowOp (Lminus (kEqKS k (orbit h.1))))) (Xle n q T)) := by
      rintro v ⟨φ, hφ, rfl⟩ ρ
      exact h54 n q h.1 hsing hblk T hT ρ φ hφ
    -- knowledge (Theorem 6.15, transported to the plain problem)
    have hTn : T ≤ n := by
      have : (T : ℝ) ≤ n := by nlinarith
      exact_mod_cast this
    have hMk : Mcoll h k k = horbit h := by simp [Mcoll, hier]
    obtain ⟨h1, h2⟩ := h615 n q h hbase W (KSub n k) A T hTn
    rw [hMk] at h1 h2
    set δ : ℝ := C615 * X ^ (1 / (2 : ℝ) ^ (k - 1)) with hδdef
    have hδ : ‖app (liftA ((kEqOrbit (q := q) k h.1).knowOp (kEqKS k (orbit h.1))))
        (A.psi' T)‖ ≤ δ := by
      rw [knowledge_transport k h hKD hBk, h1]
      exact h2
    have h318 := lemma_3_18 (kEqOrbit (q := q) k h.1) hdist (kEqKS k (orbit h.1))
      (kEqKS_isKS k (by omega) h.1) A T (C54 / Real.sqrt n) δ (by positivity) hac hδ
    have hγ2 : (C54 / Real.sqrt n) ^ 2 = C54 ^ 2 * (1 / (n : ℝ)) := by
      rw [div_pow, Real.sq_sqrt hnpos.le]
      ring
    have hδ2 : δ ^ 2 = C615 ^ 2 * Y := by
      have hexp : (1 / (2 : ℝ) ^ (k - 1)) * 2 = 1 / m := by
        have : (2 : ℝ) ^ (k - 1) = 2 * (2 : ℝ) ^ (k - 2) := by
          have hk1 : k - 1 = (k - 2) + 1 := by omega
          rw [hk1, pow_succ]
          ring
        rw [this, hm]
        field_simp
      rw [hδdef, mul_pow, ← Real.rpow_natCast (X ^ (1 / (2 : ℝ) ^ (k - 1))) 2,
        ← Real.rpow_mul hX0]
      push_cast
      rw [hexp]
    calc (kEqOrbit (q := q) k h.1).successProb A T ≤ (C54 / Real.sqrt n + δ) ^ 2 := h318
      _ ≤ 2 * (C54 / Real.sqrt n) ^ 2 + 2 * δ ^ 2 := arith_sq _ _
      _ = 2 * C54 ^ 2 * (1 / (n : ℝ)) + 2 * C615 ^ 2 * Y := by rw [hγ2, hδ2]; ring
      _ ≤ (2 * C54 ^ 2 + 2 * C615 ^ 2 + 1 / K0) * (1 / (n : ℝ) + Y) := by
          have hK1 : 0 ≤ 1 / K0 := by positivity
          nlinarith [mul_nonneg (sq_nonneg C54) hY0, mul_nonneg (sq_nonneg C615) hn0,
            mul_nonneg hK1 hn0, mul_nonneg hK1 hY0]
  · -- many queries: the success probability is at most one
    push_neg at hT
    have hle1 := successProb_le_one (kEqOrbit (q := q) k h.1) hdist A T
    have hapos : 0 < a := by
      have : (4 : ℝ) ≤ (2 : ℝ) ^ k := by
        calc (4 : ℝ) = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
      linarith
    have hab : a - b = m := by
      have h2k : (2 : ℝ) ^ k = 4 * (2 : ℝ) ^ (k - 2) := by
        have : k = (k - 2) + 2 := by omega
        conv_lhs => rw [this]
        rw [pow_add]
        norm_num
        ring
      rw [ha, hb, hm, h2k]
      ring
    have hc2 : 0 < c₀ / 2 := by positivity
    -- `X ≥ (c₀/2)^a`
    have hTa : (c₀ / 2) ^ a * (n : ℝ) ^ a ≤ (T : ℝ) ^ a := by
      rw [← Real.mul_rpow hc2.le hnpos.le]
      exact Real.rpow_le_rpow (by positivity) (by linarith) hapos.le
    have hXge : (c₀ / 2) ^ a ≤ X := by
      have hnb : 0 < (n : ℝ) ^ b := Real.rpow_pos_of_pos hnpos _
      rw [hX, le_div_iff₀ hnb]
      have hnab : (n : ℝ) ^ b ≤ (n : ℝ) ^ a := by
        apply Real.rpow_le_rpow_of_exponent_le hn1
        linarith
      calc (c₀ / 2) ^ a * (n : ℝ) ^ b ≤ (c₀ / 2) ^ a * (n : ℝ) ^ a :=
            mul_le_mul_of_nonneg_left hnab (Real.rpow_nonneg hc2.le _)
        _ ≤ (T : ℝ) ^ a := hTa
    have hYge : K0 ≤ Y := by
      rw [hK0, hY, div_eq_mul_one_div a m, Real.rpow_mul hc2.le]
      exact Real.rpow_le_rpow (Real.rpow_nonneg hc2.le _) hXge (by positivity)
    have h1Y : 1 ≤ 1 / K0 * Y := by
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hK0pos, one_mul]
      exact hYge
    calc (kEqOrbit (q := q) k h.1).successProb A T ≤ 1 := hle1
      _ ≤ 1 / K0 * Y := h1Y
      _ ≤ (2 * C54 ^ 2 + 2 * C615 ^ 2 + 1 / K0) * (1 / (n : ℝ) + Y) := by
          have hK1 : 0 ≤ 1 / K0 := by positivity
          nlinarith [mul_nonneg (sq_nonneg C54) hY0, mul_nonneg (sq_nonneg C615) hY0,
            mul_nonneg (sq_nonneg C54) hn0, mul_nonneg (sq_nonneg C615) hn0,
            mul_nonneg hK1 hn0]
