-- Prove2me | solution 1 for KDistinctLB.theorem_6_15
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T07:03:38.482803+00:00
-- url     : https://prove2.me/submissions/dae51fd9-1d34-43f1-9e4c-48f6e58915b3

import Mathlib
import Definitions.hex_66.hex_c4.Def_KDistinctLB_QueryModel
import Definitions.hex_4e.hex_f5.Def_KDistinctLB_HiddenProblem
import Definitions.hex_84.hex_09.Def_KDistinctLB_Knowledge
import Definitions.hex_98.hex_ca.Def_KDistinctLB_Partitions
import Definitions.hex_31.hex_02.Def_KDistinctLB_Highlighted
import Theorems.hex_61.hex_b7.Thm_KDistinctLB_proposition_3_2
import Theorems.hex_09.hex_d7.Thm_KDistinctLB_proposition_3_19
import Theorems.hex_0a.hex_fd.Thm_KDistinctLB_eq_3_30
import Theorems.hex_bc.hex_87.Thm_KDistinctLB_corollary_3_24
import Theorems.hex_be.hex_1e.Thm_KDistinctLB_lemma_6_8
import Theorems.hex_ef.hex_7d.Thm_KDistinctLB_corollary_6_7
import Theorems.hex_f9.hex_4a.Thm_KDistinctLB_lemma_6_13
import Theorems.hex_b1.hex_2a.Thm_KDistinctLB_lemma_6_14

open Classical

universe u v w

open KDistinctLB

namespace KD615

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

section Orbit

variable {n : ℕ}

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

lemma hier_succ (k ℓ : ℕ) (h : HPart n) (hℓ : ℓ ≤ k - 1) (hℓ1 : 1 ≤ ℓ)
    (hne : (hier h k (ℓ + 1)).2.Nonempty) :
    hier h k ℓ = splitOff (hier h k (ℓ + 1)) ((hier h k (ℓ + 1)).2.max' hne) := by
  unfold hier
  have : k - ℓ = (k - (ℓ + 1)) + 1 := by omega
  rw [this, Function.iterate_succ_apply', splitMax]
  unfold hier at hne
  rw [dif_pos hne]

lemma numBlocks_hier (k : ℕ) (h : HPart n) (hhl : IsHighlighted h) (hk : h.2.card = k)
    (j : ℕ) (hj : j ≤ k - 1) (ℓ : ℕ) (hℓk : ℓ ≠ k) :
    numBlocksOfSize h.1 ℓ ≤ numBlocksOfSize (splitMax^[j] h).1 ℓ := by
  obtain ⟨_, _, _, h4⟩ := hier_facts k h hhl hk j hj
  have hout : ∀ B : Quotient h.1, blockSize h.1 B = ℓ → Quotient.out B ∉ h.2 := by
    intro B hB hx
    obtain ⟨b, hb⟩ := hhl
    have hxb : blk h.1 (Quotient.out B) = b := by
      rw [hb] at hx
      exact (Finset.mem_filter.mp hx).2
    rw [blk, Quotient.out_eq] at hxb
    apply hℓk
    rw [← hB, ← hk, hb, ← hxb]
    rfl
  unfold numBlocksOfSize
  refine Finset.card_le_card_of_injOn
    (fun B => blk (splitMax^[j] h).1 (Quotient.out B)) ?_ ?_
  · intro B hB
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hB ⊢
    unfold blockSize at hB ⊢
    rw [h4 _ (hout B hB), blk, Quotient.out_eq]
    exact hB
  · intro B hB B' hB' hBB
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hB hB'
    have hmem : Quotient.out B' ∈ blockSet (splitMax^[j] h).1
        (blk (splitMax^[j] h).1 (Quotient.out B)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hBB.symm⟩
    rw [h4 _ (hout B hB)] at hmem
    have := (Finset.mem_filter.mp hmem).2
    rw [blk, blk, Quotient.out_eq, Quotient.out_eq] at this
    exact this.symm

lemma mem_orbit_self (μ : Setoid (Fin n)) : μ ∈ orbit μ :=
  mem_orbit.mpr ⟨1, congrArg Prod.fst (permHPart_one (μ, ∅))⟩


end Orbit

section Analytic

variable {n q : ℕ} [NeZero q]

lemma app_apply {ι κ : Type*} [Fintype ι] (K : Matrix κ ι ℂ) (v : EuclideanSpace ℂ ι) (k : κ) :
    app K v k = ∑ i, K k i * v i := by
  simp [app, Matrix.mulVec, dotProduct]

lemma norm_sq_eq {ι : Type*} [Fintype ι] (v : EuclideanSpace ℂ ι) :
    ‖v‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _))]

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

lemma lift68 {W : Type*} [Fintype W] [DecidableEq W] (μo : Setoid (Fin n)) (a : Fin n)
    (ha : blockSet μo (blk μo a) = {a}) (t : ℕ) (ψ : EuclideanSpace ℂ (Inp n q × Reg n q W))
    (hψ : InTensor (Xle n q t) ψ) :
    (numBlocksOfSize μo 1 : ℝ) *
        ‖app (liftA ((hlUniform (q := q) (horbit (μo, {a}))).knowOp
          (hlKS (horbit (μo, {a}))))) ψ‖ ^ 2 ≤
      t * ‖app (liftA (plainUniform (q := q) (orbit μo)).Ups) ψ‖ ^ 2 := by
  rw [norm_liftA_sq, norm_liftA_sq, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_le_sum (fun w _ => lemma_6_8 μo a ha t _ (hψ w))

lemma plainUniform_dist (Mc : Finset (Setoid (Fin n))) (hMc : Mc.Nonempty) :
    (plainUniform (q := q) Mc).IsDistribution ∧ (plainUniform (q := q) Mc).TypesPos := by
  have hc : (0 : ℝ) < Mc.card := by exact_mod_cast hMc.card_pos
  refine ⟨⟨prob_plainUniform_nonneg Mc, ?_⟩, fun μ => by
    rw [typeProb_plainUniform]
    exact one_div_pos.mpr hc⟩
  have hsum : ∑ j, (plainUniform (q := q) Mc).prob j =
      ∑ μ, (plainUniform (q := q) Mc).typeProb μ := by
    simp only [HiddenProblem.typeProb]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.sum_eq_single ((plainUniform (q := q) Mc).typ j)]
    · rw [if_pos rfl]
    · intro b _ hb
      rw [if_neg (Ne.symm hb)]
    · simp
  rw [hsum]
  simp only [typeProb_plainUniform, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
    nsmul_eq_mul]
  field_simp

lemma hlKS_isKS (Mc : Finset (HPart n)) (hne : ∀ μ ∈ Mc, μ.2.Nonempty) :
    IsKnowledgeSystem (hlKS Mc) := by
  intro μ
  refine ⟨?_, ?_⟩
  · intro h0
    have h0' : μ.1.2 ⊆ ∅ := h0
    exact (hne μ.1 μ.2).ne_empty (Finset.subset_empty.mp h0')
  · intro S S' hSS' hS
    have hS' : μ.1.2 ⊆ S := hS
    exact hS'.trans hSS'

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


end Analytic

section Real

/-! ### Real-variable lemmas -/

lemma telescope (G : ℕ → ℝ) (c : ℝ) (t : ℕ) (h0 : G 0 = 0)
    (hstep : ∀ j, j < t → G (j + 1) ^ 2 - G j ^ 2 ≤ c) :
    G t ^ 2 ≤ t * c := by
  have key : ∀ j, j ≤ t → G j ^ 2 ≤ j * c := by
    intro j
    induction j with
    | zero => intro _; simp [h0]
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 := hstep j (by omega)
      push_cast
      linarith
  exact key t le_rfl

lemma step_arith (X g Xb gb : ℝ) (hX0 : 0 ≤ X) (hg0 : 0 ≤ g) (hX : X ≤ Xb) (hg : g ≤ gb) :
    2 * X * g + g ^ 2 ≤ 2 * Xb * gb + gb ^ 2 := by
  have hXb : 0 ≤ Xb := le_trans hX0 hX
  have h1 : X * g ≤ Xb * gb := mul_le_mul hX hg hg0 hXb
  have h2 : g ^ 2 ≤ gb ^ 2 := pow_le_pow_left₀ hg0 hg 2
  linarith

/-- The constants of the induction on the level `ℓ = m + 1`. -/
noncomputable def cseq (c1 a b : ℝ) : ℕ → ℝ
  | 0 => c1
  | m + 1 => Real.sqrt (4 * a * b * cseq c1 a b m + 4 * b ^ 2 * cseq c1 a b m ^ 2)

lemma cseq_pos (c1 a b : ℝ) (hc1 : 0 < c1) (ha : 0 < a) (hb : 0 < b) :
    ∀ m, 0 < cseq c1 a b m := by
  intro m
  induction m with
  | zero => exact hc1
  | succ m ih =>
    show 0 < Real.sqrt (4 * a * b * cseq c1 a b m + 4 * b ^ 2 * cseq c1 a b m ^ 2)
    apply Real.sqrt_pos.mpr
    positivity

lemma alpha_succ (m : ℕ) :
    (1 - 1 / (2 : ℝ) ^ (m + 1) + 1) / 2 = 1 - 1 / (2 : ℝ) ^ (m + 1 + 1) := by
  rw [pow_succ (2 : ℝ) (m + 1)]
  field_simp
  ring

lemma alpha_nonneg (m : ℕ) : 0 ≤ 1 - 1 / (2 : ℝ) ^ (m + 1) := by
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := one_le_pow₀ (by norm_num)
  have h2 : 1 / (2 : ℝ) ^ (m + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact h1
  linarith

/-- From `G² ≤ s · (K (s/n)^α / n)` to `G ≤ √K · (s/n)^((α+1)/2)`. -/
lemma level_conv (G K s n α : ℝ) (hG : 0 ≤ G) (hK : 0 ≤ K) (hs : 0 ≤ s) (hn : 0 < n)
    (hα : 0 ≤ α) (hb : G ^ 2 ≤ s * (K * (s / n) ^ α / n)) :
    G ≤ Real.sqrt K * (s / n) ^ ((α + 1) / 2) := by
  have hx : 0 ≤ s / n := div_nonneg hs hn.le
  have e1 : s * (K * (s / n) ^ α / n) = K * (s / n) ^ (α + 1) := by
    rw [Real.rpow_add' hx (by linarith), Real.rpow_one]
    field_simp
  have e2 : Real.sqrt (K * (s / n) ^ (α + 1)) = Real.sqrt K * (s / n) ^ ((α + 1) / 2) := by
    rw [Real.sqrt_mul hK, Real.sqrt_eq_rpow ((s / n) ^ (α + 1)), ← Real.rpow_mul hx,
      show (α + 1) * (1 / 2) = (α + 1) / 2 by ring]
  rw [e1] at hb
  calc G = Real.sqrt (G ^ 2) := (Real.sqrt_sq hG).symm
    _ ≤ Real.sqrt (K * (s / n) ^ (α + 1)) := Real.sqrt_le_sqrt hb
    _ = _ := e2

/-- The final exponent identity. -/
lemma final_exp (k : ℕ) (hk : 2 ≤ k) (t n : ℝ) (ht : 0 ≤ t) (hn : 0 < n) :
    t * (t / n) ^ (1 - 1 / (2 : ℝ) ^ (k - 1)) / Real.sqrt n =
      (t ^ ((2 : ℝ) ^ k - 1) / n ^ (3 * (2 : ℝ) ^ (k - 2) - 1)) ^ (1 / (2 : ℝ) ^ (k - 1)) := by
  have h2k : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have h2k2 : (2 : ℝ) ^ (k - 2) = (2 : ℝ) ^ (k - 1) / 2 := by
    rw [show k - 1 = (k - 2) + 1 by omega, pow_succ]
    ring
  rw [h2k, h2k2]
  set r : ℝ := (2 : ℝ) ^ (k - 1) with hr
  have hr1 : (2 : ℝ) ≤ r := by
    rw [hr]
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (k - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hr0 : 0 < r := by linarith
  rw [Real.div_rpow (Real.rpow_nonneg ht _) (Real.rpow_nonneg hn.le _), ← Real.rpow_mul ht,
    ← Real.rpow_mul hn.le, Real.div_rpow ht hn.le, Real.sqrt_eq_rpow]
  have e1 : (2 * r - 1) * (1 / r) = 1 + (1 - 1 / r) := by
    field_simp
    ring
  have e2 : (3 * (r / 2) - 1) * (1 / r) = (1 - 1 / r) + 1 / 2 := by
    field_simp
    ring
  have hpos : 1 + (1 - 1 / r) ≠ 0 := by
    have : 1 / r ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hr0 (by norm_num)]
      linarith
    linarith
  rw [e1, e2, Real.rpow_add' ht hpos, Real.rpow_one, Real.rpow_add hn]
  ring


/-! ### The three estimates as statements about real sequences -/

/-- Level one: from `n_1 ‖Υ⁺_1ψ‖² ≤ s ‖Υ_∘ψ‖² = s` and `n_1 ≥ c₀ n`. -/
lemma one_real (G s nb c₀ n : ℝ) (hG : 0 ≤ G) (hc₀ : 0 < c₀) (hn : 0 < n) (hs : 0 ≤ s)
    (hnb : c₀ * n ≤ nb) (h68 : nb * G ^ 2 ≤ s * 1 ^ 2) :
    G ≤ Real.sqrt (1 / c₀) * (s / n) ^ (1 - 1 / (2 : ℝ) ^ (0 + 1)) := by
  have hcn : 0 < c₀ * n := by positivity
  have hG2 : G ^ 2 ≤ s / (c₀ * n) := by
    rw [le_div_iff₀ hcn]
    have h1 : G ^ 2 * (c₀ * n) ≤ G ^ 2 * nb := mul_le_mul_of_nonneg_left hnb (sq_nonneg _)
    rw [one_pow, mul_one] at h68
    linarith
  have e : (1 : ℝ) - 1 / (2 : ℝ) ^ (0 + 1) = 1 / 2 := by norm_num
  rw [e, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul (by positivity),
    show 1 / c₀ * (s / n) = s / (c₀ * n) by field_simp]
  calc G = Real.sqrt (G ^ 2) := (Real.sqrt_sq hG).symm
    _ ≤ _ := Real.sqrt_le_sqrt hG2

/-- The induction step (Lemma 6.13 with Lemma 6.14 and Corollary 6.7). -/
lemma step_real (n : ℕ) (hn : (0 : ℝ) < n) (a c Cm α : ℝ) (ha : 0 < a) (hc : 0 < c)
    (hCm : 0 < Cm) (hα : 0 ≤ α) (f g x d1 d2 : ℕ → ℝ) (hg0 : ∀ j, 0 ≤ g j)
    (hx0 : ∀ j, 0 ≤ x j) (hd10 : ∀ j, 0 ≤ d1 j) (hd20 : ∀ j, 0 ≤ d2 j)
    (hD1 : ∀ j, d1 j ≤ c / Real.sqrt n * f j) (hD2 : ∀ j, d2 j ≤ c / Real.sqrt n * f (j + 1))
    (hX : ∀ j, x j ≤ a / Real.sqrt n)
    (h613 : ∀ j, g (j + 1) ^ 2 - g j ^ 2 ≤ 2 * x j * (d1 j + d2 j) + (d1 j + d2 j) ^ 2)
    (hg00 : g 0 = 0) (ih : ∀ s : ℕ, s ≤ n → f s ≤ Cm * ((s : ℝ) / n) ^ α) (s : ℕ) (hs : s ≤ n) :
    g s ≤ Real.sqrt (4 * a * c * Cm + 4 * c ^ 2 * Cm ^ 2) * ((s : ℝ) / n) ^ ((α + 1) / 2) := by
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn
  have hsq : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn.le
  set U : ℝ := ((s : ℝ) / n) ^ α with hU
  have hsn' : (s : ℝ) ≤ n := by exact_mod_cast hs
  have hU0 : 0 ≤ U := Real.rpow_nonneg (by positivity) _
  have hU1 : U ≤ 1 := Real.rpow_le_one (by positivity) (by rw [div_le_one hn]; exact hsn') hα
  have hfj : ∀ j, j ≤ s → f j ≤ Cm * U := by
    intro j hj
    calc f j ≤ Cm * ((j : ℝ) / n) ^ α := ih j (by omega)
      _ ≤ Cm * U := by
        apply mul_le_mul_of_nonneg_left _ hCm.le
        apply Real.rpow_le_rpow (by positivity) _ hα
        apply div_le_div_of_nonneg_right _ hn.le
        exact_mod_cast hj
  set K : ℝ := 4 * a * c * Cm + 4 * c ^ 2 * Cm ^ 2 with hK
  have hK0 : 0 ≤ K := by positivity
  have hU2 : U ^ 2 ≤ U := by
    calc U ^ 2 = U * U := by ring
      _ ≤ U * 1 := mul_le_mul_of_nonneg_left hU1 hU0
      _ = U := by ring
  have hinc : ∀ j, j < s → g (j + 1) ^ 2 - g j ^ 2 ≤ K * U / n := by
    intro j hj
    have hcs : 0 ≤ c / Real.sqrt n := by positivity
    have e1 := mul_le_mul_of_nonneg_left (hfj j (by omega)) hcs
    have e2 := mul_le_mul_of_nonneg_left (hfj (j + 1) (by omega)) hcs
    have hg : d1 j + d2 j ≤ c / Real.sqrt n * (2 * Cm * U) := by
      have e : c / Real.sqrt n * (2 * Cm * U) =
          c / Real.sqrt n * (Cm * U) + c / Real.sqrt n * (Cm * U) := by ring
      rw [e]
      linarith [hD1 j, hD2 j]
    have hstep := step_arith (x j) (d1 j + d2 j) (a / Real.sqrt n)
      (c / Real.sqrt n * (2 * Cm * U)) (hx0 j) (add_nonneg (hd10 j) (hd20 j)) (hX j) hg
    have hcomp : 2 * (a / Real.sqrt n) * (c / Real.sqrt n * (2 * Cm * U)) +
        (c / Real.sqrt n * (2 * Cm * U)) ^ 2 =
        (4 * a * c * Cm * U + 4 * c ^ 2 * Cm ^ 2 * U ^ 2) / n := by
      have key : ∀ r : ℝ, r ≠ 0 → (n : ℝ) = r ^ 2 →
          2 * (a / r) * (c / r * (2 * Cm * U)) + (c / r * (2 * Cm * U)) ^ 2 =
            (4 * a * c * Cm * U + 4 * c ^ 2 * Cm ^ 2 * U ^ 2) / n := by
        intro r hr hnr
        rw [hnr]
        field_simp
        ring
      exact key _ hsn.ne' hsq.symm
    have hfin : (4 * a * c * Cm * U + 4 * c ^ 2 * Cm ^ 2 * U ^ 2) / n ≤ K * U / n := by
      apply div_le_div_of_nonneg_right _ hn.le
      have h1 : 4 * c ^ 2 * Cm ^ 2 * U ^ 2 ≤ 4 * c ^ 2 * Cm ^ 2 * U :=
        mul_le_mul_of_nonneg_left hU2 (by positivity)
      have e : K * U = 4 * a * c * Cm * U + 4 * c ^ 2 * Cm ^ 2 * U := by rw [hK]; ring
      rw [e]
      linarith
    linarith [h613 j]
  have htel := telescope g (K * U / n) s hg00 hinc
  exact level_conv (g s) K s n α (hg0 s) hK0 (Nat.cast_nonneg _) hn hα htel

/-- The last level (Corollary 3.24 with Corollary 6.7). -/
lemma last_real (n : ℕ) (hn : (0 : ℝ) < n) (c C α : ℝ) (hc : 0 < c) (hC : 0 < C)
    (hα : 0 ≤ α) (f d1 d2 : ℕ → ℝ) (G : ℝ)
    (hD1 : ∀ j, d1 j ≤ c / Real.sqrt n * f j) (hD2 : ∀ j, d2 j ≤ c / Real.sqrt n * f (j + 1))
    (ih : ∀ s : ℕ, s ≤ n → f s ≤ C * ((s : ℝ) / n) ^ α) (t : ℕ) (ht : t ≤ n)
    (hG : G ≤ ∑ j ∈ Finset.range t, (d1 j + d2 j)) :
    G ≤ 2 * c * C * ((t : ℝ) * ((t : ℝ) / n) ^ α / Real.sqrt n) := by
  set U : ℝ := ((t : ℝ) / n) ^ α with hU
  have hfj : ∀ j, j ≤ t → f j ≤ C * U := by
    intro j hj
    calc f j ≤ C * ((j : ℝ) / n) ^ α := ih j (by omega)
      _ ≤ C * U := by
        apply mul_le_mul_of_nonneg_left _ hC.le
        apply Real.rpow_le_rpow (by positivity) _ hα
        apply div_le_div_of_nonneg_right _ hn.le
        exact_mod_cast hj
  have hb : ∀ j ∈ Finset.range t, d1 j + d2 j ≤ c / Real.sqrt n * (2 * C * U) := by
    intro j hj
    have hjt : j < t := Finset.mem_range.mp hj
    have hcs : 0 ≤ c / Real.sqrt n := by positivity
    have e1 := mul_le_mul_of_nonneg_left (hfj j (by omega)) hcs
    have e2 := mul_le_mul_of_nonneg_left (hfj (j + 1) (by omega)) hcs
    have e : c / Real.sqrt n * (2 * C * U) =
        c / Real.sqrt n * (C * U) + c / Real.sqrt n * (C * U) := by ring
    rw [e]
    linarith [hD1 j, hD2 j]
  have hsum := Finset.sum_le_sum hb
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  calc G ≤ ∑ j ∈ Finset.range t, (d1 j + d2 j) := hG
    _ ≤ (t : ℝ) * (c / Real.sqrt n * (2 * C * U)) := hsum
    _ = 2 * c * C * ((t : ℝ) * U / Real.sqrt n) := by ring

end Real

section Main

variable {n q : ℕ} [NeZero q]

/-- `‖Υ⁺_ℓ ψ‖` for the collection `M_ℓ`. -/
noncomputable def Gk (h : HPart n) (k ℓ : ℕ) {W : Type*} [Fintype W] [DecidableEq W]
    (ψ : EuclideanSpace ℂ (Inp n q × Reg n q W)) : ℝ :=
  ‖app (liftA ((hlUniform (q := q) (Mcoll h k ℓ)).knowOp (hlKS (Mcoll h k ℓ)))) ψ‖

/-- `‖Ψ^∂_ℓ ψ‖` for the collection `M_ℓ`. -/
noncomputable def Dk (h : HPart n) (k ℓ : ℕ) {W : Type*} [Fintype W] [DecidableEq W]
    (ψ : EuclideanSpace ℂ (Inp n q × Reg n q W)) : ℝ :=
  ‖app ((hlUniform (q := q) (Mcoll h k ℓ)).psiDel (W := W) (hlKS (Mcoll h k ℓ))) ψ‖

/-- `‖ΞΥ⁺_ℓ ψ‖` for the collection `M_ℓ`. -/
noncomputable def Xk (h : HPart n) (k ℓ : ℕ) {W : Type*} [Fintype W] [DecidableEq W]
    (ψ : EuclideanSpace ℂ (Inp n q × Reg n q W)) : ℝ :=
  ‖app (Xi (q := q) (Mcoll h k ℓ) W)
    (app (liftA ((hlUniform (q := q) (Mcoll h k ℓ)).knowOp (hlKS (Mcoll h k ℓ)))) ψ)‖

omit [NeZero q] in
lemma mcoll_facts (k : ℕ) (h : HPart n) (hhl : IsHighlighted h) (hk : h.2.card = k) (ℓ : ℕ)
    (hℓ1 : 1 ≤ ℓ) (hℓk : ℓ ≤ k) :
    (∀ μ ∈ Mcoll h k ℓ, IsHighlighted μ ∧ μ.2.card = ℓ) ∧ hier h k ℓ ∈ Mcoll h k ℓ := by
  have hF := hier_facts k h hhl hk (k - ℓ) (by omega)
  refine ⟨fun μ hμ => ?_, ?_⟩
  · obtain ⟨π, rfl⟩ := mem_horbit.mp hμ
    refine ⟨isHighlighted_perm π _ hF.1, ?_⟩
    rw [card_perm]
    show (splitMax^[k - ℓ] h).2.card = ℓ
    rw [hF.2.1]
    omega
  · exact mem_horbit.mpr ⟨1, permHPart_one _⟩

end Main

end KD615

open KD615 in
/-- **Theorem 6.15** (k-Distinctness knowledge; arXiv:2604.05133v2, p. 44). -/
theorem solution :
    ∀ (k : ℕ), 2 ≤ k → ∀ c₀ : ℝ, 0 < c₀ → ∃ C : ℝ, 0 < C ∧
      ∀ (n q : ℕ) [NeZero q], ∀ (h : HPart n), IsKDistBase k c₀ h →
      ∀ (W : Type u) [Fintype W] [DecidableEq W] (R : Type v) [Fintype R]
        (A : QueryAlg n q W R) (t : ℕ), t ≤ n →
        ‖app (liftA ((hlUniform (q := q) (Mcoll h k k)).knowOp (hlKS (Mcoll h k k))))
            (A.psi' t)‖ =
            ‖app (liftA ((hlUniform (q := q) (Mcoll h k k)).knowOp (hlKS (Mcoll h k k))))
              (A.psi t)‖ ∧
          ‖app (liftA ((hlUniform (q := q) (Mcoll h k k)).knowOp (hlKS (Mcoll h k k))))
              (A.psi t)‖ ≤
            C * ((t : ℝ) ^ ((2 : ℝ) ^ k - 1) / (n : ℝ) ^ (3 * (2 : ℝ) ^ (k - 2) - 1)) ^
              (1 / (2 : ℝ) ^ (k - 1)) := by
  intro k hk c₀ hc₀
  obtain ⟨C67, hC67, h67⟩ := corollary_6_7.{u} k hk c₀ hc₀
  obtain ⟨C614, hC614, h614⟩ := lemma_6_14.{u, 0} k hk c₀ hc₀
  set c1 : ℝ := Real.sqrt (1 / c₀) with hc1
  have hc1pos : 0 < c1 := Real.sqrt_pos.mpr (by positivity)
  have hcs := cseq_pos c1 C614 C67 hc1pos hC614 hC67
  refine ⟨2 * C67 * cseq c1 C614 C67 (k - 2), by have := hcs (k - 2); positivity, ?_⟩
  intro n q _ h hbase W _ _ R _ A0 t ht
  rw [← retarget_psi A0 t, ← retarget_psi' A0 t]
  set A := retarget A0 with hAdef
  have hbase' := hbase
  obtain ⟨hhl, hkc, _, hcnt⟩ := hbase'
  have hkn : k ≤ n := by
    have h1 := Finset.card_le_univ h.2
    rw [hkc, Fintype.card_fin] at h1
    exact h1
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  -- the collections `M_ℓ`
  have hMc : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ k →
      (∀ μ ∈ Mcoll h k ℓ, IsHighlighted μ ∧ μ.2.card = ℓ) ∧ hier h k ℓ ∈ Mcoll h k ℓ :=
    fun ℓ h1 h2 => mcoll_facts k h hhl hkc ℓ h1 h2
  have hKS : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ k → IsKnowledgeSystem (hlKS (Mcoll h k ℓ)) := by
    intro ℓ h1 h2
    apply hlKS_isKS
    intro μ hμ
    exact Finset.card_pos.mp (by rw [((hMc ℓ h1 h2).1 μ hμ).2]; omega)
  have hpos : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ k → ∀ μ : Mcoll h k ℓ,
      (0 : ℝ) < 1 / ((Mcoll h k ℓ).card : ℝ) := by
    intro ℓ h1 h2 _
    have : 0 < (Mcoll h k ℓ).card := Finset.card_pos.mpr ⟨_, (hMc ℓ h1 h2).2⟩
    positivity
  have h324 : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ k → ∀ s, Gk h k ℓ (A.psi' s) = Gk h k ℓ (A.psi s) ∧
      Gk h k ℓ (A.psi s) ≤
        ∑ j ∈ Finset.range s, (Dk h k ℓ (A.psi' j) + Dk h k ℓ (A.psi (j + 1))) :=
    fun ℓ h1 h2 s =>
      corollary_3_24 (hlUniform (q := q) (Mcoll h k ℓ)) (hlKS (Mcoll h k ℓ)) (hKS ℓ h1 h2) A s
  have h319 : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ k → Gk h k ℓ (A.psi 0) = 0 :=
    fun ℓ h1 h2 => (proposition_3_19 (W := W) (hlUniform (q := q) (Mcoll h k ℓ))).1
      (hlKS (Mcoll h k ℓ)) (hKS ℓ h1 h2) A
  -- level one (Lemma 6.8)
  have hF1 := hier_facts k h hhl hkc (k - 1) (by omega)
  have hc1card : (hier h k 1).2.card = 1 := by
    show (splitMax^[k - 1] h).2.card = 1
    rw [hF1.2.1]
    omega
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hc1card
  set μo := (hier h k 1).1 with hμo
  have hμ1 : hier h k 1 = (μo, {a}) := Prod.ext rfl ha
  have haS : blockSet μo (blk μo a) = {a} := by
    obtain ⟨b, hb0⟩ := (hF1.1 : IsHighlighted (hier h k 1))
    have hb : (hier h k 1).2 = blockSet (hier h k 1).1 b := hb0
    rw [ha] at hb
    have hab : blk μo a = b := by
      have hm : a ∈ blockSet μo b := by rw [← hb]; exact Finset.mem_singleton_self a
      simp only [blockSet, Finset.mem_filter, Finset.mem_univ, true_and] at hm
      exact hm
    rw [hab, ← hb]
  have hs1 : c₀ * n ≤ numBlocksOfSize μo 1 := by
    have h1 : numBlocksOfSize h.1 1 ≤ numBlocksOfSize μo 1 :=
      numBlocks_hier k h hhl hkc (k - 1) (by omega) 1 (by omega)
    have h2 := hcnt 1 le_rfl (by omega)
    calc c₀ * n ≤ numBlocksOfSize h.1 1 := h2
      _ ≤ numBlocksOfSize μo 1 := by exact_mod_cast h1
  have hMo : μo ∈ orbit μo := mem_orbit_self μo
  obtain ⟨hdist, hposU⟩ := plainUniform_dist (q := q) (orbit μo) ⟨_, hMo⟩
  have hlev1 : ∀ s : ℕ, Gk h k (0 + 1) (A.psi s) ≤
      cseq c1 C614 C67 0 * ((s : ℝ) / n) ^ (1 - 1 / (2 : ℝ) ^ (0 + 1)) := by
    intro s
    have hψ := (proposition_3_2 A s).1
    have hone := (eq_3_30 (plainUniform (q := q) (orbit μo)) hdist hposU A ⟨μo, hMo⟩ s).1
    have h68 := lift68 μo a haS s (A.psi s) hψ
    rw [hone] at h68
    have hG : Gk h k (0 + 1) (A.psi s) =
        ‖app (liftA ((hlUniform (q := q) (horbit (μo, {a}))).knowOp
          (hlKS (horbit (μo, {a}))))) (A.psi s)‖ := by
      show ‖app (liftA ((hlUniform (q := q) (horbit (hier h k 1))).knowOp
          (hlKS (horbit (hier h k 1))))) (A.psi s)‖ = _
      rw [hμ1]
    rw [hG]
    exact one_real _ (s : ℝ) _ c₀ n (norm_nonneg _) hc₀ hnpos (Nat.cast_nonneg _) hs1 h68
  -- induction on the level (Lemma 6.13, Lemma 6.14, Corollary 6.7)
  have hlev : ∀ m, m + 1 ≤ k - 1 → ∀ s : ℕ, s ≤ n →
      Gk h k (m + 1) (A.psi s) ≤
        cseq c1 C614 C67 m * ((s : ℝ) / n) ^ (1 - 1 / (2 : ℝ) ^ (m + 1)) := by
    intro m
    induction m with
    | zero => intro _ s _; exact hlev1 s
    | succ m ih =>
      intro hm s hs
      have ih' := ih (by omega)
      have hD1 : ∀ j, Dk h k (m + 1 + 1) (A.psi' j) ≤
          C67 / Real.sqrt n * Gk h k (m + 1) (A.psi j) := by
        intro j
        have hD : Dk h k (m + 1 + 1) (A.psi' j) ≤
            C67 / Real.sqrt n * Gk h k (m + 1) (A.psi' j) :=
          h67 n q h hbase (m + 1) (by omega) (by omega) W (A.psi' j)
        rw [(h324 (m + 1) (by omega) (by omega) j).1] at hD
        exact hD
      have hD2 : ∀ j, Dk h k (m + 1 + 1) (A.psi (j + 1)) ≤
          C67 / Real.sqrt n * Gk h k (m + 1) (A.psi (j + 1)) :=
        fun j => h67 n q h hbase (m + 1) (by omega) (by omega) W (A.psi (j + 1))
      have hX : ∀ j, Xk h k (m + 1 + 1) (A.psi' j) ≤ C614 / Real.sqrt n :=
        fun j => h614 n q h hbase (m + 1 + 1) (by omega) (by omega) W (Finset (Fin n)) A j
      have h613 : ∀ j, Gk h k (m + 1 + 1) (A.psi (j + 1)) ^ 2 -
          Gk h k (m + 1 + 1) (A.psi j) ^ 2 ≤
          2 * Xk h k (m + 1 + 1) (A.psi' j) *
            (Dk h k (m + 1 + 1) (A.psi' j) + Dk h k (m + 1 + 1) (A.psi (j + 1))) +
          (Dk h k (m + 1 + 1) (A.psi' j) + Dk h k (m + 1 + 1) (A.psi (j + 1))) ^ 2 :=
        fun j => lemma_6_13 (Mcoll h k (m + 1 + 1))
          (fun μ hμ => ((hMc (m + 1 + 1) (by omega) (by omega)).1 μ hμ).1)
          (fun _ => 1 / ((Mcoll h k (m + 1 + 1)).card : ℝ))
          (hpos (m + 1 + 1) (by omega) (by omega)) A j
      have hstep := step_real n hnpos C614 C67 (cseq c1 C614 C67 m)
        (1 - 1 / (2 : ℝ) ^ (m + 1)) hC614 hC67 (hcs m) (alpha_nonneg m)
        (fun j => Gk h k (m + 1) (A.psi j)) (fun j => Gk h k (m + 1 + 1) (A.psi j))
        (fun j => Xk h k (m + 1 + 1) (A.psi' j)) (fun j => Dk h k (m + 1 + 1) (A.psi' j))
        (fun j => Dk h k (m + 1 + 1) (A.psi (j + 1)))
        (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
        (fun _ => norm_nonneg _) hD1 hD2 hX h613
        (h319 (m + 1 + 1) (by omega) (by omega)) ih' s hs
      rw [alpha_succ m] at hstep
      exact hstep
  -- the last level (Corollary 3.24, Corollary 6.7)
  have h324k := h324 k (by omega) le_rfl t
  refine ⟨h324k.1, ?_⟩
  have hD1k : ∀ j, Dk h k k (A.psi' j) ≤ C67 / Real.sqrt n * Gk h k (k - 2 + 1) (A.psi j) := by
    intro j
    have hD : Dk h k (k - 2 + 1 + 1) (A.psi' j) ≤
        C67 / Real.sqrt n * Gk h k (k - 2 + 1) (A.psi' j) :=
      h67 n q h hbase (k - 2 + 1) (by omega) (by omega) W (A.psi' j)
    rw [(h324 (k - 2 + 1) (by omega) (by omega) j).1, show k - 2 + 1 + 1 = k by omega] at hD
    exact hD
  have hD2k : ∀ j, Dk h k k (A.psi (j + 1)) ≤
      C67 / Real.sqrt n * Gk h k (k - 2 + 1) (A.psi (j + 1)) := by
    intro j
    have hD : Dk h k (k - 2 + 1 + 1) (A.psi (j + 1)) ≤
        C67 / Real.sqrt n * Gk h k (k - 2 + 1) (A.psi (j + 1)) :=
      h67 n q h hbase (k - 2 + 1) (by omega) (by omega) W (A.psi (j + 1))
    rw [show k - 2 + 1 + 1 = k by omega] at hD
    exact hD
  have hlast := last_real n hnpos C67 (cseq c1 C614 C67 (k - 2)) (1 - 1 / (2 : ℝ) ^ (k - 2 + 1))
    hC67 (hcs (k - 2)) (alpha_nonneg (k - 2)) (fun j => Gk h k (k - 2 + 1) (A.psi j))
    (fun j => Dk h k k (A.psi' j)) (fun j => Dk h k k (A.psi (j + 1))) (Gk h k k (A.psi t))
    hD1k hD2k (hlev (k - 2) (by omega)) t ht h324k.2
  rw [show k - 2 + 1 = k - 1 by omega, final_exp k hk (t : ℝ) n (Nat.cast_nonneg _) hnpos] at hlast
  exact hlast
