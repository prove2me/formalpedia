-- Prove2me | solution 1 for AutLimits.corollary_9
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:43:32.885891+00:00
-- url     : https://prove2.me/submissions/ab9cf879-4fa5-4d79-9fb1-faa39f3a18af

import Mathlib
import Definitions.hex_17.hex_2a.Def_AutLimits_Codes
import Theorems.hex_a9.hex_e6.Thm_AutLimits_lemma_22

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open Matrix Pointwise

namespace AC9

open AutLimits

/-! ### The standard symplectic form -/

section Symp

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma omega_apply (a b : ι ⊕ ι) : omegaMat ι a b = if a = Sum.swap b then 1 else 0 := by
  rcases a with i | i <;> rcases b with j | j <;>
    simp [omegaMat, Matrix.one_apply, eq_comm]

lemma symp_eq (v w : BVec ι) : symp v w = ∑ a, v a * w (Sum.swap a) := by
  unfold symp sympForm
  rw [Matrix.toBilin'_apply]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_eq_single (Sum.swap a)]
  · rw [omega_apply, if_pos (Sum.swap_swap a).symm, mul_one]
  · intro b _ hb
    rw [omega_apply, if_neg (fun h => hb (by rw [h, Sum.swap_swap])), mul_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma symp_comm (v w : BVec ι) : symp v w = symp w v := by
  rw [symp_eq, symp_eq, ← (Equiv.sumComm ι ι).sum_comp]
  apply Finset.sum_congr rfl
  intro a _
  simp only [Equiv.sumComm_apply, Sum.swap_swap]
  ring

lemma symp_add_left (u v w : BVec ι) : symp (u + v) w = symp u w + symp v w := by
  unfold symp; rw [LinearMap.map_add₂]

lemma symp_add_right (u v w : BVec ι) : symp u (v + w) = symp u v + symp u w := by
  unfold symp; rw [map_add]

lemma symp_sub_left (u v w : BVec ι) : symp (u - v) w = symp u w - symp v w := by
  unfold symp; rw [LinearMap.map_sub₂]

lemma symp_smul_left (c : ZMod 2) (u w : BVec ι) : symp (c • u) w = c * symp u w := by
  unfold symp; rw [LinearMap.map_smul₂, smul_eq_mul]

lemma symp_smul_right (c : ZMod 2) (u w : BVec ι) : symp u (c • w) = c * symp u w := by
  unfold symp; rw [map_smul, smul_eq_mul]

lemma symp_sum_left {α : Type} (s : Finset α) (f : α → BVec ι) (w : BVec ι) :
    symp (∑ a ∈ s, f a) w = ∑ a ∈ s, symp (f a) w := by
  unfold symp; rw [LinearMap.map_sum₂]

lemma symp_sum_right {α : Type} (s : Finset α) (f : α → BVec ι) (w : BVec ι) :
    symp w (∑ a ∈ s, f a) = ∑ a ∈ s, symp w (f a) := by
  unfold symp; rw [map_sum]

lemma mem_sympPerp (U : Submodule (ZMod 2) (BVec ι)) (v : BVec ι) :
    v ∈ sympPerp U ↔ ∀ u ∈ U, symp u v = 0 := by
  unfold sympPerp
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  rfl

lemma symp_single (v : BVec ι) (a : ι ⊕ ι) : symp v (Pi.single (Sum.swap a) 1) = v a := by
  rw [symp_eq, Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    rw [Pi.single_apply, if_neg, mul_zero]
    intro h; apply hb
    have := congrArg Sum.swap h
    simpa using this
  · intro h; exact absurd (Finset.mem_univ _) h

lemma symp_nondeg : (sympForm ι).Nondegenerate := by
  constructor
  · intro m hm
    ext a
    have := hm (Pi.single (Sum.swap a) 1)
    have h2 : symp m (Pi.single (Sum.swap a) 1) = m a := symp_single m a
    unfold symp at h2
    rw [h2] at this
    simpa using this
  · intro m hm
    ext a
    have := hm (Pi.single (Sum.swap a) 1)
    have h2 : symp m (Pi.single (Sum.swap a) 1) = m a := symp_single m a
    rw [symp_comm] at h2
    unfold symp at h2
    rw [h2] at this
    simpa using this

lemma symp_refl : (sympForm ι).IsRefl := by
  intro x y h
  have : symp x y = 0 := h
  rw [symp_comm] at this
  exact this

lemma omega_mul_left (A : BMat ι) (a b : ι ⊕ ι) : (omegaMat ι * A) a b = A (Sum.swap a) b := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (Sum.swap a)]
  · rw [omega_apply, if_pos (Sum.swap_swap a).symm, one_mul]
  · intro x _ hx
    rw [omega_apply, if_neg (fun h => hx (by rw [h, Sum.swap_swap])), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma omega_mul_right (A : BMat ι) (a b : ι ⊕ ι) : (A * omegaMat ι) a b = A a (Sum.swap b) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (Sum.swap b)]
  · rw [omega_apply, if_pos rfl, mul_one]
  · intro x _ hx
    rw [omega_apply, if_neg hx, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma omega_mul_self : omegaMat ι * omegaMat ι = 1 := by
  ext a b
  rw [omega_mul_left, omega_apply, Matrix.one_apply]
  congr 1
  apply propext
  constructor
  · intro h; have := congrArg Sum.swap h; simpa using this
  · intro h; rw [h]

end Symp

/-! ### Symplectic matrices -/

section SpFacts

variable {k : ℕ}

lemma J_eq : Matrix.J (Fin k) (ZMod 2) = omegaMat (Fin k) := by
  unfold Matrix.J omegaMat
  have : (-1 : Matrix (Fin k) (Fin k) (ZMod 2)) = 1 := by
    ext i j
    rw [Matrix.neg_apply, Matrix.one_apply]
    split_ifs <;> decide
  rw [this]

lemma sp_transpose (h : Sp (Fin k)) :
    (toBMat h)ᵀ * omegaMat (Fin k) * toBMat h = omegaMat (Fin k) := by
  have := SymplecticGroup.mem_iff'.mp h.2
  rwa [J_eq] at this

lemma sp_inv_mul (h : Sp (Fin k)) : toBMat h⁻¹ * toBMat h = 1 := by
  have h1 : ((h⁻¹ * h : Sp (Fin k)) : BMat (Fin k)) = toBMat h⁻¹ * toBMat h := rfl
  rw [← h1, inv_mul_cancel]; rfl

lemma sp_mul_inv (h : Sp (Fin k)) : toBMat h * toBMat h⁻¹ = 1 := by
  have h1 : ((h * h⁻¹ : Sp (Fin k)) : BMat (Fin k)) = toBMat h * toBMat h⁻¹ := rfl
  rw [← h1, mul_inv_cancel]; rfl

lemma hi_formula (h : Sp (Fin k)) (a e : Fin k ⊕ Fin k) :
    toBMat h⁻¹ a e = toBMat h (Sum.swap e) (Sum.swap a) := by
  have h1 : omegaMat (Fin k) * (toBMat h)ᵀ * omegaMat (Fin k) = toBMat h⁻¹ := by
    calc omegaMat (Fin k) * (toBMat h)ᵀ * omegaMat (Fin k)
        = omegaMat (Fin k) * ((toBMat h)ᵀ * omegaMat (Fin k) * toBMat h) * toBMat h⁻¹ := by
          rw [show omegaMat (Fin k) * ((toBMat h)ᵀ * omegaMat (Fin k) * toBMat h) * toBMat h⁻¹ =
              omegaMat (Fin k) * (toBMat h)ᵀ * omegaMat (Fin k) * (toBMat h * toBMat h⁻¹) by
              simp only [Matrix.mul_assoc], sp_mul_inv, Matrix.mul_one]
      _ = toBMat h⁻¹ := by rw [sp_transpose, omega_mul_self, Matrix.one_mul]
  rw [← h1, omega_mul_right, omega_mul_left, Matrix.transpose_apply]

end SpFacts

/-! ### Rotating a logical basis by a symplectic matrix -/

section Rot

variable {Q : Type} [Fintype Q] [DecidableEq Q] {k : ℕ}

/-- The logical basis rotated by `h`: `vec' b = Σ_a h_{a b} vec a`. -/
def rot {C : StabilizerCode Q k} (L : LogicalBasis C) (h : Sp (Fin k)) : LogicalBasis C where
  vec := fun b => ∑ a, toBMat h a b • L.vec a
  mem_perp := fun b => Submodule.sum_mem _ (fun a _ => Submodule.smul_mem _ _ (L.mem_perp a))
  symp_vec := by
    intro b d
    rw [symp_sum_left]
    simp_rw [symp_smul_left, symp_sum_right, symp_smul_right, L.symp_vec]
    conv_rhs => rw [← sp_transpose h]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro x _; apply Finset.sum_congr rfl; intro y _; ring

lemma logicalMat_rot {C : StabilizerCode Q k} (L : LogicalBasis C) (h : Sp (Fin k))
    (M : BMat Q) : logicalMat (rot L h) M = toBMat h⁻¹ * logicalMat L M * toBMat h := by
  ext a b
  simp only [logicalMat, rot, Matrix.of_apply, Matrix.mul_apply]
  rw [Matrix.mulVec_sum]
  simp_rw [Matrix.mulVec_smul, symp_sum_left, symp_smul_left, symp_sum_right, symp_smul_right,
    hi_formula]
  simp only [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  rw [← (Equiv.sumComm (Fin k) (Fin k)).sum_comp]
  apply Finset.sum_congr rfl
  intro e _
  simp only [Equiv.sumComm_apply, Sum.swap_swap]
  ring

end Rot

/-! ### `g ⊗ I` -/

section Ext

variable {k₀ k : ℕ} (hk : k₀ ≤ k)

abbrev emb : Fin k₀ ⊕ Fin k₀ → Fin k ⊕ Fin k := Sum.map (Fin.castLE hk) (Fin.castLE hk)

lemma emb_inj : Function.Injective (emb hk) :=
  Sum.map_injective.mpr ⟨Fin.castLE_injective hk, Fin.castLE_injective hk⟩

lemma emb_swap (a : Fin k₀ ⊕ Fin k₀) : Sum.swap (emb hk a) = emb hk (Sum.swap a) := by
  rcases a with i | i <;> rfl

lemma qubit_emb (a : Fin k₀ ⊕ Fin k₀) : ((qubitOf (emb hk a) : Fin k) : ℕ) < k₀ := by
  rcases a with i | i <;> simp [emb, qubitOf, i.2]

lemma mem_range_of (p : Fin k ⊕ Fin k) (hp : ((qubitOf p : Fin k) : ℕ) < k₀) :
    ∃ a, emb hk a = p := by
  rcases p with i | i
  · exact ⟨Sum.inl ⟨i.1, hp⟩, by simp [emb]; rfl⟩
  · exact ⟨Sum.inr ⟨i.1, hp⟩, by simp [emb]; rfl⟩

lemma emb_ne (a : Fin k₀ ⊕ Fin k₀) (p : Fin k ⊕ Fin k) (hp : k₀ ≤ ((qubitOf p : Fin k) : ℕ)) :
    emb hk a ≠ p := by
  intro h
  have := qubit_emb hk a
  rw [h] at this
  omega

lemma ext_img (A : BMat (Fin k₀)) (a b : Fin k₀ ⊕ Fin k₀) :
    extendFirst hk A (emb hk a) (emb hk b) = A a b := by
  unfold extendFirst
  simp only [Matrix.of_apply]
  have h1 : ∀ a' b' : Fin k₀ ⊕ Fin k₀,
      (Sum.map (Fin.castLE hk) (Fin.castLE hk) a' = emb hk a ∧
        Sum.map (Fin.castLE hk) (Fin.castLE hk) b' = emb hk b) ↔ (a' = a ∧ b' = b) := by
    intro a' b'
    exact and_congr (emb_inj hk).eq_iff (emb_inj hk).eq_iff
  simp_rw [h1]
  rw [if_neg (fun h => by have := qubit_emb hk a; omega)]
  simp [ite_and]

lemma ext_out_left (A : BMat (Fin k₀)) (p q : Fin k ⊕ Fin k)
    (hp : k₀ ≤ ((qubitOf p : Fin k) : ℕ)) :
    extendFirst hk A p q = if p = q then 1 else 0 := by
  unfold extendFirst
  simp only [Matrix.of_apply]
  rw [Finset.sum_eq_zero, zero_add]
  · by_cases hpq : p = q
    · rw [if_pos ⟨hpq, hp⟩, if_pos hpq]
    · rw [if_neg (fun h => hpq h.1), if_neg hpq]
  · intro a _
    apply Finset.sum_eq_zero
    intro b _
    rw [if_neg (fun h => emb_ne hk a p hp h.1)]

lemma ext_out_right (A : BMat (Fin k₀)) (p q : Fin k ⊕ Fin k)
    (hq : k₀ ≤ ((qubitOf q : Fin k) : ℕ)) :
    extendFirst hk A p q = if p = q then 1 else 0 := by
  unfold extendFirst
  simp only [Matrix.of_apply]
  rw [Finset.sum_eq_zero, zero_add]
  · by_cases hpq : p = q
    · subst hpq; rw [if_pos ⟨rfl, hq⟩, if_pos rfl]
    · rw [if_neg (fun h => hpq h.1), if_neg hpq]
  · intro a _
    apply Finset.sum_eq_zero
    intro b _
    rw [if_neg (fun h => emb_ne hk b q hq h.2)]

lemma ext_one : extendFirst hk (1 : BMat (Fin k₀)) = 1 := by
  ext p q
  by_cases hp : k₀ ≤ ((qubitOf p : Fin k) : ℕ)
  · rw [ext_out_left hk _ p q hp, Matrix.one_apply]
  · by_cases hq : k₀ ≤ ((qubitOf q : Fin k) : ℕ)
    · rw [ext_out_right hk _ p q hq, Matrix.one_apply]
    · obtain ⟨a, rfl⟩ := mem_range_of hk p (by omega)
      obtain ⟨b, rfl⟩ := mem_range_of hk q (by omega)
      rw [ext_img, Matrix.one_apply, Matrix.one_apply]
      by_cases hab : a = b
      · subst hab; simp
      · rw [if_neg hab, if_neg (fun h => hab (emb_inj hk h))]

lemma ext_mul (A B : BMat (Fin k₀)) :
    extendFirst hk (A * B) = extendFirst hk A * extendFirst hk B := by
  ext p q
  rw [Matrix.mul_apply]
  by_cases hp : k₀ ≤ ((qubitOf p : Fin k) : ℕ)
  · rw [ext_out_left hk _ p q hp]
    simp_rw [ext_out_left hk A p _ hp]
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [ext_out_left hk _ p q hp]
  · obtain ⟨a, rfl⟩ := mem_range_of hk p (by omega)
    by_cases hq : k₀ ≤ ((qubitOf q : Fin k) : ℕ)
    · rw [ext_out_right hk _ _ q hq, if_neg (emb_ne hk a q hq)]
      symm
      apply Finset.sum_eq_zero
      intro r _
      by_cases hr : k₀ ≤ ((qubitOf r : Fin k) : ℕ)
      · rw [ext_out_right hk A _ r hr, if_neg (emb_ne hk a r hr), zero_mul]
      · obtain ⟨c, rfl⟩ := mem_range_of hk r (by omega)
        rw [ext_out_right hk B _ q hq, if_neg (emb_ne hk c q hq), mul_zero]
    · obtain ⟨b, rfl⟩ := mem_range_of hk q (by omega)
      rw [ext_img, Matrix.mul_apply]
      have hsub : (Finset.univ.image (emb hk)) ⊆ (Finset.univ : Finset (Fin k ⊕ Fin k)) :=
        Finset.subset_univ _
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_image (fun x _ y _ hxy => emb_inj hk hxy)]
        apply Finset.sum_congr rfl
        intro c _
        rw [ext_img, ext_img]
      · intro r _ hr
        have hr' : k₀ ≤ ((qubitOf r : Fin k) : ℕ) := by
          by_contra hlt
          obtain ⟨c, hc⟩ := mem_range_of hk r (by omega)
          exact hr (Finset.mem_image.mpr ⟨c, Finset.mem_univ _, hc⟩)
        rw [ext_out_right hk A _ r hr', if_neg (emb_ne hk a r hr'), zero_mul]

lemma ext_pow (A : BMat (Fin k₀)) (n : ℕ) : extendFirst hk (A ^ n) = (extendFirst hk A) ^ n := by
  induction n with
  | zero => simp only [pow_zero]; exact ext_one hk
  | succ m ih => rw [pow_succ, pow_succ, ext_mul, ih]

lemma ext_eq_one (A : BMat (Fin k₀)) (h : extendFirst hk A = 1) : A = 1 := by
  ext a b
  have := congrFun (congrFun h (emb hk a)) (emb hk b)
  rw [ext_img, Matrix.one_apply] at this
  rw [this, Matrix.one_apply]
  by_cases hab : a = b
  · subst hab; simp
  · rw [if_neg hab, if_neg (fun h => hab (emb_inj hk h))]

end Ext

/-! ### Codes and logical bases -/

section Code

variable {Q : Type} [Fintype Q] [DecidableEq Q]

lemma pair_indep {I : Type} [Fintype I] [DecidableEq I] (U : Submodule (ZMod 2) (BVec Q))
    (v w : I → BVec Q) (hvw : ∀ i j, symp (v i) (w j) = if i = j then 1 else 0)
    (hUw : ∀ u ∈ U, ∀ j, symp u (w j) = 0) :
    LinearIndependent (ZMod 2) v ∧ U ⊓ Submodule.span (ZMod 2) (Set.range v) = ⊥ := by
  have key : ∀ u ∈ U, ∀ g : I → ZMod 2, u = ∑ i, g i • v i → ∀ j, g j = 0 := by
    intro u hu g hg j
    have h1 := hUw u hu j
    rw [hg, symp_sum_left] at h1
    simp_rw [symp_smul_left, hvw] at h1
    simpa using h1
  constructor
  · rw [Fintype.linearIndependent_iff]
    intro g hg j
    exact key 0 U.zero_mem g hg.symm j
  · rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_inf] at hx
    obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).mp hx.2
    rw [Submodule.mem_bot, ← hg]
    have := key x hx.1 g hg.symm
    simp [this]

lemma finrank_sup_span {I : Type} [Fintype I] (U : Submodule (ZMod 2) (BVec Q)) (v : I → BVec Q)
    (hli : LinearIndependent (ZMod 2) v)
    (hdis : U ⊓ Submodule.span (ZMod 2) (Set.range v) = ⊥) :
    Module.finrank (ZMod 2) ↥(U ⊔ Submodule.span (ZMod 2) (Set.range v)) =
      Module.finrank (ZMod 2) U + Fintype.card I := by
  have := Submodule.finrank_sup_add_finrank_inf_eq U (Submodule.span (ZMod 2) (Set.range v))
  rw [hdis, finrank_bot, add_zero, finrank_span_eq_card hli] at this
  exact this

lemma perp_eq {k : ℕ} (C : StabilizerCode Q k) (L : LogicalBasis C) :
    C.space ⊔ Submodule.span (ZMod 2) (Set.range L.vec) = sympPerp C.space := by
  obtain ⟨hli, hdis⟩ := pair_indep C.space L.vec (fun j => L.vec (Sum.swap j))
    (by
      intro i j
      rw [L.symp_vec, omega_apply, Sum.swap_swap])
    (fun u hu j => (mem_sympPerp _ _).mp (L.mem_perp _) u hu)
  apply Submodule.eq_of_le_of_finrank_le
  · apply sup_le
    · intro c hc
      rw [mem_sympPerp]
      intro u hu
      exact C.isotropic u hu c hc
    · rw [Submodule.span_le]
      rintro _ ⟨a, rfl⟩
      exact L.mem_perp a
  · rw [finrank_sup_span _ _ hli hdis]
    unfold sympPerp
    rw [LinearMap.BilinForm.finrank_orthogonal symp_nondeg, Module.finrank_fintype_fun_eq_card,
      Fintype.card_sum, Fintype.card_sum, Fintype.card_fin]
    have := C.finrank_add
    omega

lemma mem_C_of {k : ℕ} (C : StabilizerCode Q k) (L : LogicalBasis C) (y : BVec Q)
    (hy : y ∈ sympPerp C.space) (hyL : ∀ a, symp y (L.vec a) = 0) : y ∈ C.space := by
  have hCC : sympPerp (sympPerp C.space) = C.space :=
    LinearMap.BilinForm.orthogonal_orthogonal symp_nondeg symp_refl C.space
  rw [← hCC, mem_sympPerp]
  intro v hv
  rw [← perp_eq C L, Submodule.mem_sup] at hv
  obtain ⟨c, hc, s, hs, rfl⟩ := hv
  rw [symp_add_left, (mem_sympPerp _ _).mp hy c hc, zero_add]
  obtain ⟨g, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).mp hs
  rw [symp_sum_left]
  apply Finset.sum_eq_zero
  intro a _
  rw [symp_smul_left, symp_comm, hyL, mul_zero]

/-! ### Automorphism gates are symplectic -/

lemma permMat_mulVec (π : Equiv.Perm Q) (u : BVec Q) :
    permMat π *ᵥ u = fun p => u (Sum.map π.symm π.symm p) := by
  ext p
  simp only [permMat, Matrix.mulVec, dotProduct, Matrix.of_apply]
  rw [Finset.sum_eq_single (Sum.map π.symm π.symm p)]
  · rw [if_pos (by rcases p with i | i <;> simp), one_mul]
  · intro q _ hq
    rw [if_neg, zero_mul]
    intro h; apply hq; rw [h]; rcases q with i | i <;> simp
  · intro h; exact absurd (Finset.mem_univ _) h

lemma permMat_symp (π : Equiv.Perm Q) (u w : BVec Q) :
    symp (permMat π *ᵥ u) (permMat π *ᵥ w) = symp u w := by
  rw [permMat_mulVec, permMat_mulVec, symp_eq, symp_eq]
  rw [← (Equiv.sumCongr π π).sum_comp]
  apply Finset.sum_congr rfl
  intro a _
  rcases a with i | i <;> simp

lemma localMat_mulVec (V : Q → Matrix (Fin 2) (Fin 2) (ZMod 2)) (u : BVec Q) (p : Q ⊕ Q) :
    (localMat V *ᵥ u) p = V (qubitOf p) (bitType p) 0 * u (Sum.inl (qubitOf p)) +
      V (qubitOf p) (bitType p) 1 * u (Sum.inr (qubitOf p)) := by
  simp only [localMat, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type]
  rw [Finset.sum_eq_single (qubitOf p), Finset.sum_eq_single (qubitOf p)]
  · simp [qubitOf, bitType]
  · intro j _ hj; rw [if_neg (by simp [qubitOf]; exact fun h => hj h.symm), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro j _ hj; rw [if_neg (by simp [qubitOf]; exact fun h => hj h.symm), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma qubit_identity : ∀ a b c d x z x' z' : ZMod 2, a * d - c * b = 1 →
    (a * x + c * z) * (b * x' + d * z') + (b * x + d * z) * (a * x' + c * z') =
      x * z' + z * x' := by decide

lemma localMat_symp (V : Q → GL (Fin 2) (ZMod 2)) (u w : BVec Q) :
    symp (localMat (fun i => (V i : Matrix (Fin 2) (Fin 2) (ZMod 2))) *ᵥ u)
      (localMat (fun i => (V i : Matrix (Fin 2) (Fin 2) (ZMod 2))) *ᵥ w) = symp u w := by
  rw [symp_eq, symp_eq, Fintype.sum_sum_type, Fintype.sum_sum_type, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [localMat_mulVec, Sum.swap_inl, Sum.swap_inr, qubitOf, bitType, Sum.elim_inl,
    Sum.elim_inr, id]
  have hdet : (V i : Matrix (Fin 2) (Fin 2) (ZMod 2)).det = 1 := by
    have hu : IsUnit (V i : Matrix (Fin 2) (Fin 2) (ZMod 2)).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (Units.isUnit (V i))
    have : ∀ x : ZMod 2, IsUnit x → x = 1 := by decide
    exact this _ hu
  rw [Matrix.det_fin_two] at hdet
  exact qubit_identity _ _ _ _ _ _ _ _ hdet

lemma autMat_symp (π : Equiv.Perm Q) (V : Q → GL (Fin 2) (ZMod 2)) (u w : BVec Q) :
    symp (autMat π V *ᵥ u) (autMat π V *ᵥ w) = symp u w := by
  unfold autMat
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, permMat_symp, localMat_symp]

lemma perp_closed {k : ℕ} (C : StabilizerCode Q k) (M : BMat Q)
    (hsym : ∀ u w, symp (M *ᵥ u) (M *ᵥ w) = symp u w) (hP : Preserves C M)
    (v : BVec Q) (hv : v ∈ sympPerp C.space) : M *ᵥ v ∈ sympPerp C.space := by
  rw [mem_sympPerp] at hv ⊢
  intro c hc
  have hc' : c ∈ C.space.map (Matrix.toLin' M) := by rw [hP]; exact hc
  obtain ⟨c', hc'', rfl⟩ := Submodule.mem_map.mp hc'
  rw [Matrix.toLin'_apply, hsym]
  exact hv c' hc''

lemma action_mod {k : ℕ} (C : StabilizerCode Q k) (L : LogicalBasis C) (M : BMat Q)
    (hsym : ∀ u w, symp (M *ᵥ u) (M *ᵥ w) = symp u w) (hP : Preserves C M)
    (b : Fin k ⊕ Fin k) :
    M *ᵥ L.vec b - ∑ p, logicalMat L M p b • L.vec p ∈ C.space := by
  apply mem_C_of C L
  · apply Submodule.sub_mem
    · exact perp_closed C M hsym hP _ (L.mem_perp b)
    · exact Submodule.sum_mem _ (fun p _ => Submodule.smul_mem _ _ (L.mem_perp p))
  · intro r
    rw [symp_sub_left, symp_sum_left]
    simp_rw [symp_smul_left, L.symp_vec, omega_apply]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    simp [logicalMat, Sum.swap_swap]

end Code

/-! ### The reduced code on the first `k₀` logical qubits -/

section Main

variable {Q : Type} [Fintype Q] [DecidableEq Q] {k₀ k : ℕ}

/-- The remaining logical `Z` operators `Z̄_j`, `j ≥ k₀`. -/
def Zv {C : StabilizerCode Q k} (L : LogicalBasis C) (k₀ : ℕ) :
    {j : Fin k // k₀ ≤ j.val} → BVec Q := fun j => L.vec (Sum.inr j.1)

lemma card_rest : Fintype.card {j : Fin k // k₀ ≤ j.val} = k - k₀ := by
  rw [Fintype.card_subtype]
  have : (Finset.univ.filter (fun j : Fin k => k₀ ≤ j.val)).map Fin.valEmbedding =
      Finset.Ico k₀ k := by
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, Finset.mem_Ico]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact ⟨hj, j.2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨x, h2⟩, h1, rfl⟩
  rw [← Finset.card_map Fin.valEmbedding, this, Nat.card_Ico]

/-- The stabilizer space of the reduced code: `C + span{Z̄_j : j ≥ k₀}`. -/
def space0 {C : StabilizerCode Q k} (L : LogicalBasis C) (k₀ : ℕ) :
    Submodule (ZMod 2) (BVec Q) :=
  C.space ⊔ Submodule.span (ZMod 2) (Set.range (Zv L k₀))

lemma span_Zv_perp {C : StabilizerCode Q k} (L : LogicalBasis C) (k₀ : ℕ) :
    Submodule.span (ZMod 2) (Set.range (Zv L k₀)) ≤ sympPerp C.space := by
  rw [Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  exact L.mem_perp _

lemma symp_span_Zv {C : StabilizerCode Q k} (L : LogicalBasis C) (k₀ : ℕ) (s s' : BVec Q)
    (hs : s ∈ Submodule.span (ZMod 2) (Set.range (Zv L k₀)))
    (hs' : s' ∈ Submodule.span (ZMod 2) (Set.range (Zv L k₀))) : symp s s' = 0 := by
  obtain ⟨g, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).mp hs
  obtain ⟨g', rfl⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).mp hs'
  rw [symp_sum_left]
  apply Finset.sum_eq_zero
  intro i _
  rw [symp_smul_left, symp_sum_right, Finset.sum_eq_zero, mul_zero]
  intro j _
  rw [symp_smul_right]
  simp only [Zv]
  rw [L.symp_vec, omega_apply, if_neg (by simp), mul_zero]

lemma space0_iso {C : StabilizerCode Q k} (L : LogicalBasis C) (k₀ : ℕ) :
    IsTotallyIsotropic (space0 L k₀) := by
  intro u hu v hv
  rw [space0, Submodule.mem_sup] at hu hv
  obtain ⟨c, hc, s, hs, rfl⟩ := hu
  obtain ⟨c', hc', s', hs', rfl⟩ := hv
  have h1 : symp c c' = 0 := C.isotropic c hc c' hc'
  have h2 : symp c s' = 0 := (mem_sympPerp _ _).mp (span_Zv_perp L k₀ hs') c hc
  have h3 : symp s c' = 0 := by
    rw [symp_comm]; exact (mem_sympPerp _ _).mp (span_Zv_perp L k₀ hs) c' hc'
  have h4 : symp s s' = 0 := symp_span_Zv L k₀ s s' hs hs'
  rw [symp_add_left, symp_add_right, symp_add_right, h1, h2, h3, h4, add_zero, add_zero]

lemma space0_finrank (C : StabilizerCode Q k) (L : LogicalBasis C) (hk : k₀ ≤ k) :
    Module.finrank (ZMod 2) (space0 L k₀) + k₀ = Fintype.card Q := by
  obtain ⟨hli, hdis⟩ := pair_indep C.space (Zv L k₀) (fun j => L.vec (Sum.inl j.1))
    (by
      intro i j
      simp only [Zv]
      rw [L.symp_vec, omega_apply]
      by_cases hij : i = j
      · subst hij; simp
      · rw [if_neg, if_neg hij]
        intro h
        apply hij
        apply Subtype.ext
        simpa using h)
    (fun u hu j => (mem_sympPerp _ _).mp (L.mem_perp _) u hu)
  rw [space0, finrank_sup_span _ _ hli hdis, card_rest]
  have := C.finrank_add
  omega

/-- The reduced code encoding the first `k₀` logical qubits. -/
def C0 (C : StabilizerCode Q k) (L : LogicalBasis C) (hk : k₀ ≤ k) (hk₀ : 1 ≤ k₀) :
    StabilizerCode Q k₀ where
  space := space0 L k₀
  isotropic := space0_iso L k₀
  finrank_add := space0_finrank C L hk
  one_le_k := hk₀

/-- Its logical basis: the first `k₀` logical pairs. -/
def L0 (C : StabilizerCode Q k) (L : LogicalBasis C) (hk : k₀ ≤ k) (hk₀ : 1 ≤ k₀) :
    LogicalBasis (C0 C L hk hk₀) where
  vec := fun a => L.vec (emb hk a)
  mem_perp := by
    intro a
    rw [mem_sympPerp]
    intro u hu
    change u ∈ space0 L k₀ at hu
    rw [space0, Submodule.mem_sup] at hu
    obtain ⟨c, hc, s, hs, rfl⟩ := hu
    rw [symp_add_left, (mem_sympPerp _ _).mp (L.mem_perp _) c hc, zero_add]
    obtain ⟨g, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).mp hs
    rw [symp_sum_left]
    apply Finset.sum_eq_zero
    intro j _
    rw [symp_smul_left]
    simp only [Zv]
    rw [L.symp_vec, omega_apply, if_neg, mul_zero]
    rw [emb_swap]
    intro h
    have h1 := qubit_emb hk (Sum.swap a)
    rw [← h] at h1
    simp only [qubitOf, Sum.elim_inr, id] at h1
    have h2 := j.2
    omega
  symp_vec := by
    intro a b
    rw [L.symp_vec, omega_apply, omega_apply, emb_swap]
    by_cases hab : a = Sum.swap b
    · rw [if_pos (by rw [hab]), if_pos hab]
    · rw [if_neg (fun h => hab (emb_inj hk h)), if_neg hab]

lemma M_Zv_mod (hk : k₀ ≤ k) (C : StabilizerCode Q k) (L : LogicalBasis C) (M : BMat Q)
    (hsym : ∀ u w, symp (M *ᵥ u) (M *ᵥ w) = symp u w) (hP : Preserves C M)
    (g : BMat (Fin k₀)) (hE : logicalMat L M = extendFirst hk g) (j : Fin k)
    (hj : k₀ ≤ j.val) :
    M *ᵥ L.vec (Sum.inr j) - L.vec (Sum.inr j) ∈ C.space := by
  have := action_mod C L M hsym hP (Sum.inr j)
  rw [hE] at this
  have hcol : ∀ p, extendFirst hk g p (Sum.inr j) = if p = Sum.inr j then 1 else 0 :=
    fun p => ext_out_right hk g p (Sum.inr j) hj
  simp_rw [hcol, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
    if_true] at this
  exact this

lemma preserves0 (hk : k₀ ≤ k) (C : StabilizerCode Q k) (L : LogicalBasis C) (hk₀ : 1 ≤ k₀)
    (M : BMat Q) (hsym : ∀ u w, symp (M *ᵥ u) (M *ᵥ w) = symp u w) (hP : Preserves C M)
    (g : BMat (Fin k₀)) (hE : logicalMat L M = extendFirst hk g) :
    Preserves (C0 C L hk hk₀) M := by
  unfold Preserves
  change (space0 L k₀).map (Matrix.toLin' M) = space0 L k₀
  have hP' : C.space.map (Matrix.toLin' M) = C.space := hP
  apply le_antisymm
  · rw [space0, Submodule.map_sup, hP']
    apply sup_le le_sup_left
    rw [Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    rw [Matrix.toLin'_apply]
    have hmod := M_Zv_mod hk C L M hsym hP g hE j.1 j.2
    have hsplit : M *ᵥ Zv L k₀ j =
        (M *ᵥ L.vec (Sum.inr j.1) - L.vec (Sum.inr j.1)) + Zv L k₀ j := by
      simp [Zv]
    rw [hsplit]
    exact Submodule.add_mem _ (Submodule.mem_sup_left hmod)
      (Submodule.mem_sup_right (Submodule.subset_span ⟨j, rfl⟩))
  · rw [space0]
    apply sup_le
    · calc C.space = C.space.map (Matrix.toLin' M) := hP'.symm
        _ ≤ (C.space ⊔ Submodule.span (ZMod 2) (Set.range (Zv L k₀))).map (Matrix.toLin' M) :=
          Submodule.map_mono le_sup_left
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      have hmod := M_Zv_mod hk C L M hsym hP g hE j.1 j.2
      have hmod' : M *ᵥ L.vec (Sum.inr j.1) - L.vec (Sum.inr j.1) ∈
          C.space.map (Matrix.toLin' M) := by rw [hP']; exact hmod
      obtain ⟨c', hc', hc'eq⟩ := Submodule.mem_map.mp hmod'
      refine Submodule.mem_map.mpr ⟨L.vec (Sum.inr j.1) - c', ?_, ?_⟩
      · exact Submodule.sub_mem _ (Submodule.mem_sup_right (Submodule.subset_span ⟨j, rfl⟩))
          (Submodule.mem_sup_left hc')
      · rw [map_sub, hc'eq, Matrix.toLin'_apply]
        simp [Zv]

lemma logicalMat_L0 (hk : k₀ ≤ k) (C : StabilizerCode Q k) (L : LogicalBasis C) (hk₀ : 1 ≤ k₀)
    (M : BMat Q) (g : BMat (Fin k₀)) (hE : logicalMat L M = extendFirst hk g) :
    logicalMat (L0 C L hk hk₀) M = g := by
  ext a b
  have h1 : logicalMat (L0 C L hk hk₀) M a b = logicalMat L M (emb hk a) (emb hk b) := by
    simp only [logicalMat, L0, Matrix.of_apply]
    rw [emb_swap]
  rw [h1, hE, ext_img]

lemma conj_pow' {k : ℕ} (H Hi X : BMat (Fin k)) (h1 : Hi * H = 1) (h2 : H * Hi = 1) (n : ℕ) :
    (H * X * Hi) ^ n = H * X ^ n * Hi := by
  induction n with
  | zero => rw [pow_zero, pow_zero, Matrix.mul_one, h2]
  | succ m ih =>
    rw [pow_succ, ih, pow_succ]
    calc H * X ^ m * Hi * (H * X * Hi) = H * X ^ m * (Hi * H) * X * Hi := by
          simp only [Matrix.mul_assoc]
      _ = H * (X ^ m * X) * Hi := by rw [h1, Matrix.mul_one]; simp only [Matrix.mul_assoc]

end Main

end AC9

open AutLimits AC9 in
/-- **Corollary 9** (forbidden prime-order automorphism logical actions on subsets of logical
qubits; arXiv:2609.19250v1, p. 81). Let `p ≥ 5` be a prime factor of `|Sp(2k₀, F₂)|` but not of
`|GL(k₀, F₂)|`. Then automorphism gates on stabilizer codes encoding `k ≥ k₀` logical qubits cannot
induce an order-`p` logical action of the form `h (g ⊗ I) h⁻¹` with `g` acting on a subset of `k₀`
logical qubits and `h` any `k`-qubit Clifford. (Since `h` is arbitrary, the subset is taken to be
the first `k₀` logical qubits.) -/
theorem solution (k₀ k p : ℕ) (hk₀ : 1 ≤ k₀) (hk : k₀ ≤ k) (hp : p.Prime) (hp5 : 5 ≤ p)
    (hSp : p ∣ Nat.card (Sp (Fin k₀))) (hGL : ¬ p ∣ Nat.card (GLk k₀))
    {Q : Type} [Fintype Q] [DecidableEq Q] (C : StabilizerCode Q k) (L : LogicalBasis C) :
    ¬ ∃ σ ∈ logicalActions L (autGates Q), orderOf σ = p ∧
      ∃ (g : Sp (Fin k₀)) (h : Sp (Fin k)),
        toBMat σ = toBMat h * extendFirst hk (toBMat g) * toBMat h⁻¹ := by
  rintro ⟨σ, ⟨M, ⟨π, V, rfl⟩, hP, hσM⟩, hord, g, h, hσ⟩
  have hsym := autMat_symp π V
  have hE : logicalMat (rot L h) (autMat π V) = extendFirst hk (toBMat g) := by
    rw [logicalMat_rot, ← hσM, hσ]
    rw [show toBMat h⁻¹ * (toBMat h * extendFirst hk (toBMat g) * toBMat h⁻¹) * toBMat h =
        (toBMat h⁻¹ * toBMat h) * extendFirst hk (toBMat g) * (toBMat h⁻¹ * toBMat h) by
        simp only [Matrix.mul_assoc]]
    rw [sp_inv_mul, Matrix.one_mul, Matrix.mul_one]
  have hmem : g ∈ logicalActions (L0 C (rot L h) hk hk₀) (autGates Q) :=
    ⟨autMat π V, ⟨π, V, rfl⟩, preserves0 hk C (rot L h) hk₀ (autMat π V) hsym hP (toBMat g) hE,
      (logicalMat_L0 hk C (rot L h) hk₀ (autMat π V) (toBMat g) hE).symm⟩
  have hordg : orderOf g = p := by
    rw [← hord, orderOf_eq_orderOf_iff]
    intro n
    have e1 : g ^ n = 1 ↔ toBMat g ^ n = 1 := by
      constructor
      · intro hg
        have := congrArg (fun x : Sp (Fin k₀) => toBMat x) hg
        simpa using this
      · intro hg
        apply Subtype.ext
        simpa using hg
    have e2 : σ ^ n = 1 ↔ toBMat σ ^ n = 1 := by
      constructor
      · intro hg
        have := congrArg (fun x : Sp (Fin k) => toBMat x) hg
        simpa using this
      · intro hg
        apply Subtype.ext
        simpa using hg
    rw [e1, e2, hσ, conj_pow' _ _ _ (sp_inv_mul h) (sp_mul_inv h), ← ext_pow]
    constructor
    · intro hg
      rw [hg, ext_one, Matrix.mul_one, sp_mul_inv]
    · intro hc
      apply ext_eq_one hk
      have h3 : toBMat h⁻¹ * (toBMat h * extendFirst hk (toBMat g ^ n) * toBMat h⁻¹) * toBMat h =
          toBMat h⁻¹ * 1 * toBMat h := by rw [hc]
      rw [show toBMat h⁻¹ * (toBMat h * extendFirst hk (toBMat g ^ n) * toBMat h⁻¹) * toBMat h =
          (toBMat h⁻¹ * toBMat h) * extendFirst hk (toBMat g ^ n) * (toBMat h⁻¹ * toBMat h) by
          simp only [Matrix.mul_assoc]] at h3
      rw [sp_inv_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one, sp_inv_mul] at h3
      exact h3
  exact AutLimits.lemma_22 k₀ p hk₀ hp hp5 hSp hGL (C0 C (rot L h) hk hk₀)
    (L0 C (rot L h) hk hk₀) g hmem hordg
