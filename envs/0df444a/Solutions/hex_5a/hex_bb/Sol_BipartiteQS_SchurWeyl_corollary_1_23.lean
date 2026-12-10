-- Prove2me | solution 1 for BipartiteQS.SchurWeyl.corollary_1_23
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-10T16:10:49.697321+00:00
-- url     : https://prove2.me/submissions/d1f9ac3e-202e-457e-a9b6-ba3fd4b54edd

/- Copyright (c) 2026 Max Petersen (@mvp593). Released under Apache 2.0 license. -/
import Mathlib
import Definitions.hex_5c.hex_b4.Def_BipartiteQS_SchurWeyl_GroupAlgebra
import Definitions.hex_63.hex_78.Def_BipartiteQS_SchurWeyl_TensorActions
import Definitions.hex_61.hex_97.Def_BipartiteQS_SchurWeyl_Young

set_option autoImplicit false

namespace BipartiteQS.SchurWeyl
open Finset Matrix
open scoped BigOperators Kronecker

variable {k r : ℕ} {fr : Frame k r}

theorem fr_le_k (i : Fin r) : fr.1 i ≤ k := by
  calc fr.1 i ≤ ∑ t, fr.1 t := Finset.single_le_sum (fun t _ => Nat.zero_le _) (Finset.mem_univ i)
    _ = k := fr.2.2

theorem card_colOf_eq (T : Box fr ≃ Fin k) (j : Fin k) :
    (Finset.univ.filter fun x => colOf T x = j).card =
      (Finset.univ.filter fun i : Fin r => j.val < fr.1 i).card := by
  classical
  have hboxes : (Finset.univ.filter fun b : Box fr => b.1.2 = j).card =
      (Finset.univ.filter fun i : Fin r => j.val < fr.1 i).card := by
    refine Finset.card_bij (fun (b : Box fr) (_ : b ∈ Finset.univ.filter fun b : Box fr => b.1.2 = j) => b.1.1) ?_ ?_ ?_
    · intro b hb
      simp only [Finset.mem_filter] at hb ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have hb2 : b.1.2 = j := hb.2
      have : j.val < fr.1 b.1.1 := hb2 ▸ b.2
      simpa using this
    · intro b₁ hb₁ b₂ hb₂ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb₁ hb₂
      exact Subtype.ext (Prod.ext h (hb₁.trans hb₂.symm))
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      refine ⟨⟨(i, j), hi⟩, ?_, rfl⟩
      simp
  have h1 : (Finset.univ.filter fun x => colOf T x = j) =
      Finset.image T (Finset.univ.filter fun b : Box fr => b.1.2 = j) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hx
      exact ⟨T.symm x, hx, Equiv.apply_symm_apply T x⟩
    · rintro ⟨b, hb, rfl⟩
      show colOf T (T b) = j
      unfold colOf
      rw [Equiv.symm_apply_apply]
      exact hb
  rw [h1, Finset.card_image_of_injective _ T.injective, hboxes]

theorem card_fin_val_lt (k m : ℕ) :
    (Finset.univ.filter fun j : Fin k => j.val < m).card = min k m := by
  classical
  have e : (Finset.univ.filter fun j : Fin k => j.val < m) =
      Finset.image (fun j : Fin (min k m) => (⟨j.val, j.2.trans_le (min_le_left _ _)⟩ : Fin k)) Finset.univ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro hj
      exact ⟨Fin.mk j.val (lt_min j.2 hj), rfl⟩
    · rintro ⟨j', _, rfl⟩
      exact j'.2.trans_le (min_le_right _ _)
  have hinj2 : Function.Injective (fun j : Fin (min k m) => (⟨j.val, j.2.trans_le (min_le_left _ _)⟩ : Fin k)) := by
    intro a b hab
    apply Fin.ext
    have hv := congrArg Fin.val hab
    simpa using hv
  rw [e, Finset.card_image_of_injective _ hinj2]
  simp

theorem mem_colGroup_iff {T : Box fr ≃ Fin k} {π : Equiv.Perm (Fin k)} :
    π ∈ colGroup T ↔ ∀ j, colOf T (π j) = colOf T j := by
  simp [colGroup]

theorem colGroup_mul_mem {T : Box fr ≃ Fin k} {π ρ : Equiv.Perm (Fin k)}
    (hπ : π ∈ colGroup T) (hρ : ρ ∈ colGroup T) : π * ρ ∈ colGroup T := by
  rw [mem_colGroup_iff] at hπ hρ ⊢
  intro j
  rw [Equiv.Perm.mul_apply, hπ, hρ]

theorem rowOf_colOf_injective (T : Box fr ≃ Fin k) :
    Function.Injective fun x => (rowOf T x, colOf T x) := by
  intro a b h
  simp only [Prod.mk.injEq] at h
  exact T.symm.injective (Subtype.ext (Prod.ext h.1 h.2))

theorem mem_rowGroup_iff {T : Box fr ≃ Fin k} {π : Equiv.Perm (Fin k)} :
    π ∈ rowGroup T ↔ ∀ j, rowOf T (π j) = rowOf T j := by
  simp [rowGroup]

theorem rowGroup_inv_mem {T : Box fr ≃ Fin k} {π : Equiv.Perm (Fin k)}
    (hπ : π ∈ rowGroup T) : π⁻¹ ∈ rowGroup T := by
  rw [mem_rowGroup_iff] at hπ ⊢
  intro j
  have h := hπ (π⁻¹ j)
  have h2 : π (π⁻¹ j) = j := by simp
  rw [h2] at h
  exact h.symm

theorem colGroup_inv_mem {T : Box fr ≃ Fin k} {π : Equiv.Perm (Fin k)}
    (hπ : π ∈ colGroup T) : π⁻¹ ∈ colGroup T := by
  rw [mem_colGroup_iff] at hπ ⊢
  intro j
  have h := hπ (π⁻¹ j)
  have h2 : π (π⁻¹ j) = j := by simp
  rw [h2] at h
  exact h.symm

theorem swap_mem_colGroup {T : Box fr ≃ Fin k} {x y : Fin k} (h : colOf T x = colOf T y) :
    Equiv.swap x y ∈ colGroup T := by
  rw [mem_colGroup_iff]
  intro j
  by_cases hj : j = x
  · subst hj
    simp [Equiv.swap_apply_left, h]
  · by_cases hj2 : j = y
    · subst hj2
      simp [Equiv.swap_apply_right, h]
    · simp [Equiv.swap_apply_of_ne_of_ne hj hj2]
/- permOp / permAlg basics -/
theorem permOp_apply_mulVec_basisVec {d : ℕ} (π : Equiv.Perm (Fin k)) (w : Word d k) :
    permOp d k π *ᵥ basisVec w = basisVec (w ∘ π.symm) := by
  classical
  ext i
  simp only [permOp, basisVec, Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single w]
  · rw [Pi.single_eq_same]
    by_cases h : i = w ∘ π.symm
    · rw [if_pos h]
      simp [Pi.single_apply, h.symm]
    · rw [if_neg h]
      simp [Pi.single_apply, h, Ne.symm h]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj]
    simp
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem perm_mul_symm_apply (π σ : Equiv.Perm (Fin k)) (x : Fin k) :
    (π * σ).symm x = σ.symm (π.symm x) := by
  rw [Equiv.symm_apply_eq]
  simp [Equiv.Perm.mul_apply]

theorem permOp_mul {d : ℕ} (π σ : Equiv.Perm (Fin k)) :
    permOp d k π * permOp d k σ = permOp d k (π * σ) := by
  classical
  ext i j
  have hfun : j ∘ (π * σ).symm = (j ∘ σ.symm) ∘ π.symm := by
    funext x
    simp [Function.comp_apply, perm_mul_symm_apply]
  simp only [Matrix.mul_apply, permOp]
  rw [Finset.sum_eq_single (j ∘ σ.symm)]
  · by_cases h : i = j ∘ (π * σ).symm
    · rw [if_pos (by rw [← hfun]; exact h), if_pos rfl, if_pos h]
      simp
    · rw [if_neg (by rw [← hfun]; exact h), if_neg h]
      simp
  · intro b _ hb
    rw [if_neg (fun h => hb h)]
    simp
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem permAlg_single_mulVec {d : ℕ} (π : Equiv.Perm (Fin k)) (w : Word d k) :
    permAlg d k (MonoidAlgebra.single π (1 : ℂ)) *ᵥ basisVec w =
      basisVec (w ∘ π.symm) := by
  classical
  have h : permAlg d k (MonoidAlgebra.single π (1 : ℂ)) = permOp d k π := by
    unfold permAlg
    rw [Finset.sum_eq_single π]
    · simp [MonoidAlgebra.coeff_single]
    · intro σ _ hσ
      simp [MonoidAlgebra.coeff_single, hσ]
    · simp
  rw [h]
  exact permOp_apply_mulVec_basisVec π w

theorem coeff_mul_sum {G : Type} [Group G] [Fintype G] [DecidableEq G]
    (a b : MonoidAlgebra ℂ G) (π : G) :
    (a * b).coeff π = ∑ σ : G, a.coeff σ * b.coeff (σ⁻¹ * π) := by
  classical
  rw [MonoidAlgebra.coeff_mul_antidiag a b π
    ((Finset.univ ×ˢ Finset.univ).filter fun p : G × G => p.1 * p.2 = π) (by simp)]
  rw [Finset.sum_filter, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Finset.sum_eq_single (σ⁻¹ * π)]
  · simp
  · intro τ _ hτ
    rw [if_neg]
    intro h
    apply hτ
    calc τ = σ⁻¹ * (σ * τ) := by group
      _ = σ⁻¹ * π := by rw [h]
  · simp

theorem permAlg_mul {d : ℕ} (a b : MonoidAlgebra ℂ (Equiv.Perm (Fin k))) :
    permAlg d k (a * b) = permAlg d k a * permAlg d k b := by
  classical
  unfold permAlg
  rw [Finset.sum_mul_sum]
  have hterm : ∀ σ τ : Equiv.Perm (Fin k),
      (a.coeff σ • permOp d k σ) * (b.coeff τ • permOp d k τ) =
        (a.coeff σ * b.coeff τ) • permOp d k (σ * τ) := by
    intro σ τ
    rw [Matrix.smul_mul, Matrix.mul_smul, permOp_mul, smul_smul]
  rw [Finset.sum_congr rfl (fun σ _ => Finset.sum_congr rfl (fun τ _ => hterm σ τ))]
  have hinner : ∀ σ : Equiv.Perm (Fin k),
      (∑ τ : Equiv.Perm (Fin k), (a.coeff σ * b.coeff τ) • permOp d k (σ * τ)) =
        ∑ π : Equiv.Perm (Fin k), (a.coeff σ * b.coeff (σ⁻¹ * π)) • permOp d k π := by
    intro σ
    have h := Equiv.sum_comp (Equiv.mulLeft σ)
      (fun π => (a.coeff σ * b.coeff (σ⁻¹ * π)) • permOp d k π)
    rw [← h]
    apply Finset.sum_congr rfl
    intro τ _
    have hστ : σ⁻¹ * (σ * τ) = τ := by group
    simp [hστ]
  rw [Finset.sum_congr rfl (fun σ _ => hinner σ)]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro π _
  rw [coeff_mul_sum a b π, Finset.sum_smul]

theorem colSym_coeff (T : Box fr ≃ Fin k) (π : Equiv.Perm (Fin k)) :
    (colSym T).coeff π =
      if π ∈ colGroup T then ((Equiv.Perm.sign π : ℤ) : ℂ) else 0 := by
  classical
  unfold colSym
  rw [MonoidAlgebra.coeff_sum]
  simp only [Finsupp.finsetSum_apply]
  by_cases hπ : π ∈ colGroup T
  · rw [if_pos hπ]
    rw [Finset.sum_eq_single π]
    · simp
    · intro σ _ hσ
      rw [MonoidAlgebra.coeff_single]
      simp only [Finsupp.single_apply]
      rw [if_neg hσ]
    · simp [hπ]
  · rw [if_neg hπ]
    apply Finset.sum_eq_zero
    intro σ hσ
    rw [MonoidAlgebra.coeff_single]
    simp only [Finsupp.single_apply]
    rw [if_neg]
    · intro h
      exact hπ (h ▸ hσ)

/- cancellation: permAlg (colSym T) *ᵥ basisVec w = 0 if swap x y ∈ colGroup and w x = w y -/
theorem permAlg_colSym_mulVec_basisVec_eq_zero {d : ℕ} {r : ℕ} {fr : Frame k r}
    (T : Box fr ≃ Fin k) (w : Word d k) {x y : Fin k} (hxy : x ≠ y)
    (hcol : colOf T x = colOf T y) (hw : w x = w y) :
    permAlg d k (colSym T) *ᵥ basisVec w = 0 := by
  classical
  have hτ : Equiv.swap x y ∈ colGroup T := swap_mem_colGroup hcol
  have hswap_sign : ∀ σ : Equiv.Perm (Fin k),
      ((Equiv.Perm.sign (σ * Equiv.swap x y) : ℤ) : ℂ) =
        -((Equiv.Perm.sign σ : ℤ) : ℂ) := by
    intro σ
    have h := Equiv.Perm.sign_mul σ (Equiv.swap x y)
    rw [Equiv.Perm.sign_swap hxy] at h
    have h2 := congrArg (fun u : ℤˣ => (u : ℤ)) h
    have h3 : ((Equiv.Perm.sign σ * -1 : ℤˣ) : ℤ) = -((Equiv.Perm.sign σ : ℤ)) := by simp
    rw [h3] at h2
    exact_mod_cast h2
  have hwswap : ∀ m : Fin k, w (Equiv.swap x y m) = w m := by
    intro m
    by_cases hm : m = x
    · subst hm
      simp [Equiv.swap_apply_left, hw]
    · by_cases hm2 : m = y
      · subst hm2
        simp [Equiv.swap_apply_right, hw]
      · simp [Equiv.swap_apply_of_ne_of_ne hm hm2]
  have hcomp : ∀ σ : Equiv.Perm (Fin k),
      w ∘ (σ * Equiv.swap x y).symm = w ∘ σ.symm := by
    intro σ
    funext m
    have h1 : (σ * Equiv.swap x y).symm m = (Equiv.swap x y).symm (σ.symm m) := by
      rw [Equiv.symm_apply_eq]
      simp [Equiv.Perm.mul_apply]
    rw [Function.comp_apply, h1]
    have hsw : (Equiv.swap x y).symm = Equiv.swap x y := by
      ext z
      by_cases hz : z = x
      · subst hz; simp [Equiv.swap_apply_left]
      · by_cases hz2 : z = y
        · subst hz2; simp [Equiv.swap_apply_right]
        · simp [Equiv.swap_apply_of_ne_of_ne hz hz2, Equiv.swap_apply_of_ne_of_ne hz hz2]
    rw [hsw]
    exact hwswap (σ.symm m)
  have hexp : permAlg d k (colSym T) =
      ∑ σ ∈ colGroup T, ((Equiv.Perm.sign σ : ℤ) : ℂ) • permOp d k σ := by
    unfold permAlg
    rw [← Finset.sum_subset (Finset.subset_univ (colGroup T)) ?_]
    · apply Finset.sum_congr rfl
      intro σ hσ
      rw [colSym_coeff T σ, if_pos hσ]
    · intro σ _ hσ
      rw [colSym_coeff T σ, if_neg hσ]
      simp
  rw [hexp, Matrix.sum_mulVec]
  have hterm : ∀ σ ∈ colGroup T,
      (((Equiv.Perm.sign σ : ℤ) : ℂ) • permOp d k σ) *ᵥ basisVec w =
        ((Equiv.Perm.sign σ : ℤ) : ℂ) • basisVec (w ∘ σ.symm) := by
    intro σ _
    rw [Matrix.smul_mulVec, permOp_apply_mulVec_basisVec]
  rw [Finset.sum_congr rfl hterm]
  apply Finset.sum_involution (fun σ _ => σ * Equiv.swap x y)
  · intro σ hσ
    rw [hcomp σ, hswap_sign σ]
    simp [neg_smul]
  · intro σ _ hf
    -- term ≠ 0 would require σ*τ = σ, impossible since τ ≠ 1
    have hτ1 : Equiv.swap x y ≠ 1 := by
      intro h1
      have := congrFun (congrArg DFunLike.coe h1) x
      simp [Equiv.swap_apply_left] at this
      exact hxy this.symm
    intro hcontra
    exact hτ1 (by
      have h3 : Equiv.swap x y = σ⁻¹ * σ := by
        calc Equiv.swap x y = σ⁻¹ * (σ * Equiv.swap x y) := by group
          _ = σ⁻¹ * σ := by rw [hcontra]
      rw [h3]
      simp)
  · intro σ hσ
    exact colGroup_mul_mem hσ hτ
  · intro σ hσ
    have h2 : (σ * Equiv.swap x y) * Equiv.swap x y = σ := by
      rw [mul_assoc, Equiv.swap_mul_self, mul_one]
    exact h2

theorem sum_freq_eq {d : ℕ} (w : Word d k) : ∑ j, freq w j = k := by
  classical
  unfold freq
  have h := Finset.card_eq_sum_card_fiberwise (f := w) (s := (Finset.univ : Finset (Fin k))) (t := (Finset.univ : Finset (Fin d))) (by intro m _; simp)
  simpa using h.symm

theorem card_filter_fin_val_lt (m : ℕ) :
    (Finset.univ.filter fun i : Fin r => i.val < m).card = min r m := by
  classical
  have e : (Finset.univ.filter fun i : Fin r => i.val < m) =
      Finset.image (fun j : Fin (min r m) => (⟨j.val, j.2.trans_le (min_le_left _ _)⟩ : Fin r)) Finset.univ := by
    ext i
    constructor
    · intro hi
      have hi2 : i.val < m := (Finset.mem_filter.mp hi).2
      refine Finset.mem_image.mpr ⟨⟨i.val, lt_min i.2 hi2⟩, Finset.mem_univ _, ?_⟩
      rfl
    · intro hi
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, lt_of_lt_of_le j.2 (min_le_right _ _)⟩
  rw [e, Finset.card_image_of_injective]
  · simp
  · intro a b hab
    exact Fin.ext (by simpa using congrArg Fin.val hab)

theorem card_filter_fin_val_le (m : ℕ) :
    (Finset.univ.filter fun i : Fin r => i.val ≤ m).card = min r (m + 1) := by
  classical
  have e : (Finset.univ.filter fun i : Fin r => i.val ≤ m) =
      Finset.image (fun j : Fin (min r (m+1)) => (⟨j.val, j.2.trans_le (min_le_left _ _)⟩ : Fin r)) Finset.univ := by
    ext i
    constructor
    · intro hi
      have hi2 : i.val ≤ m := (Finset.mem_filter.mp hi).2
      refine Finset.mem_image.mpr ⟨⟨i.val, lt_min i.2 (by omega)⟩, Finset.mem_univ _, ?_⟩
      rfl
    · intro hi
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hj : j.val < m + 1 := lt_of_lt_of_le j.2 (min_le_right _ _)
      show j.val ≤ m
      omega
  rw [e, Finset.card_image_of_injective]
  · simp
  · intro a b hab
    exact Fin.ext (by simpa using congrArg Fin.val hab)

theorem colHeight_gt_iff {j : Fin k} {t : Fin r} :
    t.val < (Finset.univ.filter fun i : Fin r => j.val < fr.1 i).card ↔ j.val < fr.1 t := by
  classical
  constructor
  · intro ht
    by_contra hcon
    push Not at hcon
    -- filter ⊆ {i | i.val < t.val}, card ≤ t.val < card, contradiction
    have hsub : (Finset.univ.filter fun i : Fin r => j.val < fr.1 i) ⊆
        Finset.univ.filter fun i : Fin r => i.val < t.val := by
      intro i hi
      rw [Finset.mem_filter] at hi ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      by_contra hc
      push Not at hc
      have hle : fr.1 i ≤ fr.1 t := fr.2.1 (Fin.le_iff_val_le_val.mpr hc)
      have h1 : j.val < fr.1 i := hi.2
      omega
    have hcard := Finset.card_le_card hsub
    rw [card_filter_fin_val_lt] at hcard
    have : min r t.val ≤ t.val := min_le_right _ _
    omega
  · intro hj
    have hsub : (Finset.univ.filter fun i : Fin r => i.val ≤ t.val) ⊆
        Finset.univ.filter fun i : Fin r => j.val < fr.1 i := by
      intro i hi
      rw [Finset.mem_filter] at hi ⊢
      have hi2 : i.val ≤ t.val := hi.2
      have hle : fr.1 t ≤ fr.1 i := fr.2.1 (Fin.le_iff_val_le_val.mpr hi2)
      exact ⟨Finset.mem_univ _, lt_of_lt_of_le hj hle⟩
    have hcard := Finset.card_le_card hsub
    rw [card_filter_fin_val_le] at hcard
    have hmin : min r (t.val + 1) = t.val + 1 := min_eq_right (by omega)
    omega

theorem card_filter_fin_val_lt' (r m : ℕ) :
    (Finset.univ.filter fun j : Fin k => j.val < m).card = min k m := by
  classical
  have e : (Finset.univ.filter fun j : Fin k => j.val < m) =
      Finset.image (fun j : Fin (min k m) => (⟨j.val, j.2.trans_le (min_le_left _ _)⟩ : Fin k)) Finset.univ := by
    ext j
    constructor
    · intro hj
      have hj2 : j.val < m := (Finset.mem_filter.mp hj).2
      refine Finset.mem_image.mpr ⟨⟨j.val, lt_min j.2 hj2⟩, Finset.mem_univ _, ?_⟩
      rfl
    · intro hj
      obtain ⟨j', _, rfl⟩ := Finset.mem_image.mp hj
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, lt_of_lt_of_le j'.2 (min_le_right _ _)⟩
  rw [e, Finset.card_image_of_injective]
  · simp
  · intro a b hab
    exact Fin.ext (by simpa using congrArg Fin.val hab)

theorem min_eq_sum_fin (a l : ℕ) (ha : a ≤ r) :
    min a l = ∑ i : Fin r, (if i.val < l ∧ i.val < a then (1 : ℕ) else 0) := by
  classical
  have hcard : (Finset.univ.filter fun i : Fin r => i.val < l ∧ i.val < a).card = min a l := by
    have e : (Finset.univ.filter fun i : Fin r => i.val < l ∧ i.val < a) =
        Finset.image (fun j : Fin (min a l) => (⟨j.val, lt_of_lt_of_le j.2 (le_trans (min_le_left _ _) ha)⟩ : Fin r)) Finset.univ := by
      ext i
      constructor
      · intro hi
        have hi2 := (Finset.mem_filter.mp hi).2
        refine Finset.mem_image.mpr ⟨⟨i.val, lt_min hi2.2 hi2.1⟩, Finset.mem_univ _, ?_⟩
        rfl
      · intro hi
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_, ?_⟩
        · exact lt_of_lt_of_le j.2 (min_le_right _ _)
        · exact lt_of_lt_of_le j.2 (min_le_left _ _)
    rw [e, Finset.card_image_of_injective]
    · simp
    · intro x y hxy
      exact Fin.ext (by simpa using congrArg Fin.val hxy)
  rw [Finset.card_filter] at hcard
  exact hcard.symm

theorem sum_min_colHeight_eq (l : ℕ) :
    (∑ j : Fin k, min ((Finset.univ.filter fun i : Fin r => j.val < fr.1 i).card) l) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin r => i.val < l), fr.1 i := by
  classical
  have hle : ∀ j : Fin k, (Finset.univ.filter fun i : Fin r => j.val < fr.1 i).card ≤ r := by
    intro j
    calc (Finset.univ.filter fun i : Fin r => j.val < fr.1 i).card
        ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = r := by simp
  rw [Finset.sum_congr rfl (fun j _ => min_eq_sum_fin _ l (hle j))]
  rw [Finset.sum_comm]
  have hR : (∑ i ∈ Finset.univ.filter (fun i : Fin r => i.val < l), fr.1 i) =
      ∑ i : Fin r, (if i.val < l then fr.1 i else 0) := by
    rw [Finset.sum_filter]
  rw [hR]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h1 : i.val < l
  · rw [if_pos h1]
    have hinner : (∑ j : Fin k, (if i.val < l ∧ i.val < (Finset.univ.filter fun i' : Fin r => j.val < fr.1 i').card then (1 : ℕ) else 0)) =
        (Finset.univ.filter fun j : Fin k => j.val < fr.1 i).card := by
      rw [Finset.card_filter]
      apply Finset.sum_congr rfl
      intro j _
      have h2 : (i.val < l ∧ i.val < (Finset.univ.filter fun i' : Fin r => j.val < fr.1 i').card) ↔ j.val < fr.1 i := by
        constructor
        · intro h
          exact colHeight_gt_iff.mp h.2
        · intro h
          exact ⟨h1, colHeight_gt_iff.mpr h⟩
      by_cases h3 : j.val < fr.1 i
      · rw [if_pos (h2.mpr h3), if_pos h3]
      · rw [if_neg (fun h => h3 (h2.mp h)), if_neg h3]
    rw [hinner]
    have hfk : fr.1 i ≤ k := fr_le_k i
    have hcardii : (Finset.univ.filter fun j : Fin k => j.val < fr.1 i).card = min k (fr.1 i) :=
      card_filter_fin_val_lt' r (fr.1 i)
    rw [hcardii, min_eq_right hfk]
  · rw [if_neg h1]
    apply Finset.sum_eq_zero
    intro j _
    rw [if_neg (fun h => h1 h.1)]

theorem exists_witness_of_not_majorized {d : ℕ} (w : Word d k) {r : ℕ} {fr : Frame k r}
    (T : Box fr ≃ Fin k) (h : ¬ Majorized (freq w) fr.1) :
    ∃ x y : Fin k, x ≠ y ∧ colOf T x = colOf T y ∧ w x = w y := by
  classical
  have htot : ∑ j, freq w j = ∑ i, fr.1 i := by
    rw [sum_freq_eq w, fr.2.2]
  have hex : ∃ l : ℕ, topSum (freq w) l >
      ∑ i ∈ Finset.univ.filter (fun i : Fin r => i.val < l), fr.1 i := by
    by_contra hcon
    push Not at hcon
    exact h ⟨hcon, htot⟩
  obtain ⟨l, hl⟩ := hex
  obtain ⟨S, hSle, hSeq⟩ : ∃ S : Finset (Fin d), S.card ≤ l ∧ ∑ j ∈ S, freq w j = topSum (freq w) l := by
    unfold topSum
    obtain ⟨S, hS, hsup⟩ := Finset.exists_mem_eq_sup
      ((Finset.univ.powerset.filter fun S => S.card ≤ l)) ⟨∅, by simp⟩ (fun S => ∑ j ∈ S, freq w j)
    exact ⟨S, (Finset.mem_filter.mp hS).2, hsup.symm⟩
  set P : Finset (Fin k) := Finset.univ.filter fun m => w m ∈ S with hPdef
  have hPcard : P.card = ∑ j ∈ S, freq w j := by
    have h := Finset.card_eq_sum_card_fiberwise (f := w) (s := P) (t := S) (by
      intro m hm
      have : w m ∈ S := (Finset.mem_filter.mp hm).2
      exact this)
    rw [h]
    apply Finset.sum_congr rfl
    intro j hj
    have hf : (P.filter fun m => w m = j) = Finset.univ.filter fun m => w m = j := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hPdef]
      constructor
      · rintro ⟨hmS, hm⟩
        exact hm
      · intro hm
        exact ⟨hm ▸ hj, hm⟩
    rw [hf]
    rfl
  have hPgt : ∑ i ∈ Finset.univ.filter (fun i : Fin r => i.val < l), fr.1 i < P.card := by
    rw [hPcard, hSeq]
    exact hl
  -- suppose no collision; then per column j, #{m∈P | colOf m=j} ≤ min(colHeight j, S.card) ≤ min(colHeight j, l)
  by_contra hcon
  push Not at hcon
  -- distinct letters per column within P
  have hdistinct : ∀ x ∈ P, ∀ y ∈ P, colOf T x = colOf T y → w x = w y → x = y := by
    intro x hx y hy hcol hw
    by_contra hne
    exact hcon x y hne hcol hw
  have hcolcard : ∀ j : Fin k, (P.filter fun m => colOf T m = j).card ≤
      min ((Finset.univ.filter fun i : Fin r => j.val < fr.1 i).card) l := by
    intro j
    refine le_min ?_ ?_
    · rw [← card_colOf_eq T j]
      refine Finset.card_le_card fun m hm => ?_
      have hm2 := (Finset.mem_filter.mp hm).2
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hm2⟩
    · have hinj : Set.InjOn w ↑(P.filter fun m => colOf T m = j) := by
        intro a ha b hb hab
        have ha' : a ∈ P.filter fun m => colOf T m = j := ha
        have hb' : b ∈ P.filter fun m => colOf T m = j := hb
        have haP : a ∈ P := (Finset.mem_filter.mp ha').1
        have hbP : b ∈ P := (Finset.mem_filter.mp hb').1
        have hacol : colOf T a = j := (Finset.mem_filter.mp ha').2
        have hbcol : colOf T b = j := (Finset.mem_filter.mp hb').2
        exact hdistinct a haP b hbP (hacol.trans hbcol.symm) hab
      have hle := Finset.card_le_card_of_injOn w (s := P.filter fun m => colOf T m = j) (t := S) (by
        intro m hm
        have hmP : m ∈ P := (Finset.mem_filter.mp hm).1
        have : w m ∈ S := (Finset.mem_filter.mp hmP).2
        exact this) hinj
      exact le_trans hle hSle
  -- sum over columns
  have hsumP : P.card = ∑ j : Fin k, (P.filter fun m => colOf T m = j).card := by
    have h := Finset.card_eq_sum_card_fiberwise (f := colOf T) (s := P) (t := (Finset.univ : Finset (Fin k))) (by intro m _; simp)
    rw [h]
  have hle2 : P.card ≤ ∑ j : Fin k, min ((Finset.univ.filter fun i : Fin r => j.val < fr.1 i).card) l := by
    rw [hsumP]
    exact Finset.sum_le_sum fun j _ => hcolcard j
  rw [sum_min_colHeight_eq] at hle2
  omega

theorem lemma_1_21_aux (d k : ℕ) (w : Word d k) (fr : Frame k k) (T : StdTableau fr)
    (h : ¬ Majorized (freq w) fr.1) :
    permAlg d k (youngSym T.1) *ᵥ basisVec w = 0 := by
  classical
  obtain ⟨x, y, hxy, hcol, hw⟩ := exists_witness_of_not_majorized w T.1 h
  have hcol0 : permAlg d k (colSym T.1) *ᵥ basisVec w = 0 :=
    permAlg_colSym_mulVec_basisVec_eq_zero T.1 w hxy hcol hw
  unfold youngSym
  rw [permAlg_mul, ← Matrix.mulVec_mulVec, hcol0, Matrix.mulVec_zero]

theorem rowSym_coeff_eq {r : ℕ} {fr : Frame k r} (T : Box fr ≃ Fin k) (π : Equiv.Perm (Fin k)) :
    (rowSym T).coeff π = if π ∈ rowGroup T then (1 : ℂ) else 0 := by
  classical
  unfold rowSym
  rw [MonoidAlgebra.coeff_sum]
  simp only [Finsupp.finsetSum_apply]
  by_cases hπ : π ∈ rowGroup T
  · rw [if_pos hπ]
    rw [Finset.sum_eq_single π]
    · simp
    · intro σ _ hσ
      rw [MonoidAlgebra.coeff_single]
      simp only [Finsupp.single_apply]
      rw [if_neg hσ]
    · simp [hπ]
  · rw [if_neg hπ]
    apply Finset.sum_eq_zero
    intro σ hσ
    rw [MonoidAlgebra.coeff_single]
    simp only [Finsupp.single_apply]
    rw [if_neg]
    · intro h
      exact hπ (h ▸ hσ)

theorem youngSym_coeff {r : ℕ} {fr : Frame k r} (T : Box fr ≃ Fin k) (π : Equiv.Perm (Fin k)) :
    (youngSym T).coeff π =
      ∑ ρ : Equiv.Perm (Fin k), (if ρ ∈ rowGroup T then (colSym T).coeff (ρ⁻¹ * π) else 0) := by
  classical
  unfold youngSym
  rw [coeff_mul_sum (rowSym T) (colSym T) π]
  apply Finset.sum_congr rfl
  intro ρ _
  rw [rowSym_coeff_eq T ρ]
  by_cases h1 : ρ ∈ rowGroup T
  · rw [if_pos h1, if_pos h1]
    simp
  · rw [if_neg h1, if_neg h1]
    simp

theorem permAlg_entry_diag {d : ℕ} (a : MonoidAlgebra ℂ (Equiv.Perm (Fin k))) (w : Word d k) :
    (permAlg d k a) w w = ∑ π : Equiv.Perm (Fin k), a.coeff π * (if w = w ∘ π.symm then (1 : ℂ) else 0) := by
  classical
  have h : (permAlg d k a) w w = ∑ π : Equiv.Perm (Fin k), a.coeff π * (permOp d k π) w w := by
    unfold permAlg
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [h]
  apply Finset.sum_congr rfl
  intro π _
  simp only [permOp]

theorem exists_entry_ne_zero_of_atMostRows {d : ℕ} {fr : Frame k k} (T : Box fr ≃ Fin k)
    (hd : AtMostRows fr d) :
    ∃ w : Word d k, permAlg d k (youngSym T) w w ≠ 0 := by
  classical
  have hlt : ∀ m : Fin k, (rowOf T m).val < d := by
    intro m
    by_contra hc
    push Not at hc
    have hb : (colOf T m).val < fr.1 (rowOf T m) := (T.symm m).2
    have hfr0 : fr.1 (rowOf T m) = 0 := hd (rowOf T m) hc
    omega
  set w : Word d k := fun m => ⟨(rowOf T m).val, hlt m⟩ with hwdef
  refine ⟨w, ?_⟩
  -- key: w ∘ u = w ↔ ∀ m, rowOf T (u m) = rowOf T m  (u a perm, as function)
  have hw_iff : ∀ u : Equiv.Perm (Fin k), (w ∘ u = w) ↔ (∀ m, rowOf T (u m) = rowOf T m) := by
    intro u
    constructor
    · intro h m
      have hm := congrFun h m
      simp only [Function.comp_apply, hwdef] at hm
      have hv := congrArg Fin.val hm
      exact Fin.ext hv
    · intro h
      funext m
      simp only [Function.comp_apply, hwdef]
      have : (rowOf T (u m)).val = (rowOf T m).val := congrArg Fin.val (h m)
      exact Fin.ext this
  -- condition for ρ∈R, σ∈C: w∘(ρσ)⁻¹=w ↔ σ=1
  have hcond : ∀ ρ ∈ rowGroup T, ∀ σ ∈ colGroup T,
      (w = w ∘ (ρ * σ).symm) ↔ σ = 1 := by
    intro ρ hρ σ hσ
    have hρrow : ∀ m, rowOf T (ρ m) = rowOf T m := (mem_rowGroup_iff.mp hρ)
    have hσcol : ∀ m, colOf T (σ m) = colOf T m := (mem_colGroup_iff.mp hσ)
    have hρinvrow : ∀ m, rowOf T (ρ⁻¹ m) = rowOf T m := by
      have hmem : ρ⁻¹ ∈ rowGroup T := by
        -- rowGroup_inv_mem is general over fr? it was proved for arbitrary frame in helpers? only colGroup_inv_mem included. reprove:
        rw [mem_rowGroup_iff] at hρ ⊢
        intro j
        have h := hρ (ρ⁻¹ j)
        have h2 : ρ (ρ⁻¹ j) = j := by simp
        rw [h2] at h
        exact h.symm
      exact mem_rowGroup_iff.mp hmem
    have hσinvcol : ∀ m, colOf T (σ⁻¹ m) = colOf T m := by
      have hmem : σ⁻¹ ∈ colGroup T := colGroup_inv_mem hσ
      exact mem_colGroup_iff.mp hmem
    constructor
    · intro h
      have hweq : w ∘ (ρ * σ).symm = w := h.symm
      have hrowapply : ∀ m, rowOf T ((ρ * σ).symm m) = rowOf T m := (hw_iff (ρ * σ).symm).mp hweq
      -- (ρσ)⁻¹ m = σ⁻¹(ρ⁻¹ m); rowOf = rowOf m and rowOf(ρ⁻¹m)=rowOf m ⇒ rowOf(σ⁻¹ a)=rowOf a ∀a
      have hσrow : ∀ a, rowOf T (σ⁻¹ a) = rowOf T a := by
        intro a
        have hm := hrowapply (ρ a)
        have h1 : (ρ * σ).symm (ρ a) = σ⁻¹ a := by
          rw [Equiv.symm_apply_eq]
          simp [Equiv.Perm.mul_apply]
        rw [h1] at hm
        rw [hm]
        exact hρrow a
      -- σ⁻¹ fixes (row,col) ⇒ σ⁻¹=1 ⇒ σ=1
      have hσinv1 : σ⁻¹ = 1 := by
        ext a
        have hpair : (rowOf T (σ⁻¹ a), colOf T (σ⁻¹ a)) = (rowOf T a, colOf T a) := by
          rw [hσrow a, hσinvcol a]
        have := rowOf_colOf_injective T hpair
        rw [this]
        simp
      exact inv_eq_one.mp hσinv1
    · intro hσ1
      subst hσ1
      have hm : ∀ m, rowOf T ((ρ * 1).symm m) = rowOf T m := by
        intro m
        have h2 : (ρ * 1).symm m = ρ⁻¹ m := by
          simp [Equiv.Perm.mul_apply]
        rw [h2]
        exact hρinvrow m
      have : w ∘ (ρ * 1).symm = w := (hw_iff (ρ * 1).symm).mpr hm
      exact this.symm
  -- entry computation
  have honeC : (1 : Equiv.Perm (Fin k)) ∈ colGroup T := by
    rw [mem_colGroup_iff]; intro j; rfl
  have hinner : ∀ ρ ∈ rowGroup T,
      (∑ π : Equiv.Perm (Fin k), (colSym T).coeff (ρ⁻¹ * π) * (if w = w ∘ π.symm then (1 : ℂ) else 0)) = 1 := by
    intro ρ hρ
    have hreindex : (∑ π : Equiv.Perm (Fin k), (colSym T).coeff (ρ⁻¹ * π) * (if w = w ∘ π.symm then (1 : ℂ) else 0)) =
        ∑ σ : Equiv.Perm (Fin k), (colSym T).coeff σ * (if w = w ∘ (ρ * σ).symm then (1 : ℂ) else 0) := by
      have h := Equiv.sum_comp (Equiv.mulLeft ρ)
        (fun π => (colSym T).coeff (ρ⁻¹ * π) * (if w = w ∘ π.symm then (1 : ℂ) else 0))
      rw [← h]
      apply Finset.sum_congr rfl
      intro σ _
      have h1 : ρ⁻¹ * (ρ * σ) = σ := by group
      have hml : Equiv.mulLeft ρ σ = ρ * σ := rfl
      rw [hml, h1]
    rw [hreindex]
    rw [Finset.sum_congr rfl (fun σ _ => by rw [colSym_coeff T σ])]
    rw [← Finset.sum_subset (Finset.subset_univ (colGroup T)) (fun σ _ hσ => by
      rw [if_neg hσ]
      simp)]
    rw [Finset.sum_eq_single 1]
    · rw [if_pos honeC]
      have hcond1 : (w = w ∘ (ρ * 1).symm) := (hcond ρ hρ 1 honeC).mpr rfl
      rw [if_pos hcond1]
      simp
    · intro σ hσ hσ1
      by_cases hc : w = w ∘ (ρ * σ).symm
      · exact absurd ((hcond ρ hρ σ hσ).mp hc) hσ1
      · rw [if_neg hc]
        simp
    · intro hmem
      exact absurd honeC hmem
  have hentry : (permAlg d k (youngSym T)) w w = ((rowGroup T).card : ℂ) := by
    rw [permAlg_entry_diag]
    have hcoeff : ∀ π, (youngSym T).coeff π =
        ∑ ρ : Equiv.Perm (Fin k), (if ρ ∈ rowGroup T then (colSym T).coeff (ρ⁻¹ * π) else 0) :=
      fun π => youngSym_coeff T π
    rw [Finset.sum_congr rfl (fun π _ => by rw [hcoeff π])]
    have hdistrib : ∀ π : Equiv.Perm (Fin k),
        (∑ ρ : Equiv.Perm (Fin k), (if ρ ∈ rowGroup T then (colSym T).coeff (ρ⁻¹ * π) else 0)) *
          (if w = w ∘ π.symm then (1 : ℂ) else 0) =
        ∑ ρ : Equiv.Perm (Fin k), ((if ρ ∈ rowGroup T then (colSym T).coeff (ρ⁻¹ * π) else 0) *
          (if w = w ∘ π.symm then (1 : ℂ) else 0)) := by
      intro π
      rw [Finset.sum_mul]
    rw [Finset.sum_congr rfl (fun π _ => hdistrib π), Finset.sum_comm]
    have hrowterm : ∀ ρ : Equiv.Perm (Fin k),
        (∑ π : Equiv.Perm (Fin k), ((if ρ ∈ rowGroup T then (colSym T).coeff (ρ⁻¹ * π) else 0) *
          (if w = w ∘ π.symm then (1 : ℂ) else 0))) =
        if ρ ∈ rowGroup T then (1 : ℂ) else 0 := by
      intro ρ
      by_cases hρ : ρ ∈ rowGroup T
      · rw [if_pos hρ]
        rw [Finset.sum_congr rfl (fun π _ => by rw [if_pos hρ])]
        exact hinner ρ hρ
      · rw [if_neg hρ]
        apply Finset.sum_eq_zero
        intro π _
        rw [if_neg hρ]
        simp
    rw [Finset.sum_congr rfl (fun ρ _ => hrowterm ρ)]
    rw [← Finset.sum_filter]
    simp [Finset.sum_const, nsmul_eq_mul]
  rw [hentry]
  have hpos : 0 < (rowGroup T).card := by
    rw [Finset.card_pos]
    exact ⟨1, by rw [mem_rowGroup_iff]; intro j; rfl⟩
  exact_mod_cast (Nat.pos_iff_ne_zero.mp hpos)

theorem corollary_1_23_aux (d k : ℕ) (fr : Frame k k) (T : StdTableau fr) :
    permAlg d k (youngSym T.1) ≠ 0 ↔ AtMostRows fr d := by
  classical
  constructor
  · intro hne
    by_contra hcon
    obtain ⟨i, hi, hfrpos⟩ : ∃ i : Fin k, d ≤ i.val ∧ fr.1 i ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hcon (fun i hi => hc i hi)
    have hkpos : 0 < k := by
      have h1 : fr.1 i ≤ ∑ j, fr.1 j := Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
      rw [fr.2.2] at h1
      omega
    -- boxes in column 0, rows 0..d
    have hbox : ∀ s : Fin (d + 1), ∃ b : Box fr, b.1 = (⟨s.val, by
        have hs1 : s.val ≤ d := Nat.le_of_lt_succ s.2
        exact lt_of_le_of_lt (le_trans hs1 hi) i.2⟩, ⟨0, hkpos⟩) := by
      intro s
      have hsle : s.val ≤ i.val := le_trans (Nat.le_of_lt_succ s.2) hi
      have hrow : (⟨s.val, lt_of_le_of_lt (le_trans (Nat.le_of_lt_succ s.2) hi) i.2⟩ : Fin k) ≤ i :=
        Fin.le_iff_val_le_val.mpr hsle
      have hfrge : fr.1 i ≤ fr.1 ⟨s.val, lt_of_le_of_lt (le_trans (Nat.le_of_lt_succ s.2) hi) i.2⟩ :=
        fr.2.1 hrow
      refine ⟨⟨(⟨s.val, _⟩, ⟨0, hkpos⟩), ?_⟩, rfl⟩
      show 0 < fr.1 ⟨s.val, _⟩
      omega
    choose boxOf hbox_eq using hbox
    set p : Fin (d + 1) → Fin k := fun s => T.1 (boxOf s) with hpdef
    have hpinj : Function.Injective p := by
      intro a b hab
      have h2 : boxOf a = boxOf b := T.1.injective hab
      have h3 := congrArg (fun b : Box fr => b.1.1.val) h2
      simp only [hbox_eq] at h3
      exact Fin.ext (by simpa using h3)
    have hpcol : ∀ s, colOf T.1 (p s) = ⟨0, hkpos⟩ := by
      intro s
      unfold colOf
      rw [hpdef]
      simp only []
      have h4 : T.1.symm (T.1 (boxOf s)) = boxOf s := by simp
      rw [h4, hbox_eq s]
    -- every basis vector killed
    have hkill : ∀ u : Word d k, permAlg d k (youngSym T.1) *ᵥ basisVec u = 0 := by
      intro u
      obtain ⟨a, -, b, -, hab, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
        (s := Finset.univ) (t := (Finset.univ : Finset (Fin d)))
        (f := fun s => u (p s)) (by simp) (by intro s _; simp)
      have hcol : colOf T.1 (p a) = colOf T.1 (p b) := by rw [hpcol a, hpcol b]
      have hxne : p a ≠ p b := fun h => hab (hpinj h)
      have hcol0 : permAlg d k (colSym T.1) *ᵥ basisVec u = 0 :=
        permAlg_colSym_mulVec_basisVec_eq_zero T.1 u hxne hcol heq
      unfold youngSym
      rw [permAlg_mul, ← Matrix.mulVec_mulVec, hcol0, Matrix.mulVec_zero]
    apply hne
    ext v u
    have h1 := congrFun (hkill u) v
    simp only [basisVec, Pi.single_apply] at h1
    simp [Matrix.mulVec, dotProduct] at h1 ⊢
    rw [Finset.sum_eq_single u] at h1
    · simpa using h1
    · intro j _ hj
      simp [hj]
    · simp
  · intro hd
    obtain ⟨w, hw⟩ := exists_entry_ne_zero_of_atMostRows T.1 hd
    intro hzero
    rw [hzero] at hw
    simp at hw

end BipartiteQS.SchurWeyl

theorem solution (d k : ℕ) (fr : BipartiteQS.SchurWeyl.Frame k k) (T : BipartiteQS.SchurWeyl.StdTableau fr) :
    BipartiteQS.SchurWeyl.permAlg d k (BipartiteQS.SchurWeyl.youngSym T.1) ≠ 0 ↔
      BipartiteQS.SchurWeyl.AtMostRows fr d :=
  BipartiteQS.SchurWeyl.corollary_1_23_aux d k fr T
