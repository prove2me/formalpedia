-- Prove2me | solution 1 for DepthOneCSS.twisted_tess
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T16:30:46.087852+00:00
-- url     : https://prove2.me/submissions/e903f199-423c-4681-b1f8-b0be74e45ca2

import Mathlib
import Definitions.hex_ed.hex_fb.Def_DepthOneCSS_CSSCode
import Definitions.hex_7e.hex_7d.Def_DepthOneCSS_Operators
import Definitions.hex_bf.hex_64.Def_DepthOneCSS_Coupling
import Definitions.hex_50.hex_f7.Def_DepthOneCSS_Tesseract

set_option autoImplicit false

open Finset Matrix Complex

open DepthOneCSS

set_option linter.unusedSectionVars false

namespace P2M_6eaae71a

section Gen
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma zmod2_cases (z : ZMod 2) : z = 0 ∨ z = 1 := by revert z; decide

lemma mem_perp (Y : Submodule (ZMod 2) (BVec ι)) (v : BVec ι) :
    v ∈ perp Y ↔ ∀ y ∈ Y, y ⬝ᵥ v = 0 := Iff.rfl

lemma supp_ind (S : Finset ι) : supp (ind S) = S := by
  ext x; simp [supp, ind]

lemma wt_ind (S : Finset ι) : wt (ind S) = S.card := by rw [wt, supp_ind]

lemma ind_supp (v : BVec ι) : ind (supp v) = v := by
  funext x
  rcases zmod2_cases (v x) with h | h <;> simp [ind, supp, h]

lemma eq_zero_of_supp (v : BVec ι) (h : supp v = ∅) : v = 0 := by
  rw [← ind_supp v, h]; funext x; simp [ind]

lemma sum_ind_mul (S : Finset ι) (f : ι → ZMod 2) : ∑ x, ind S x * f x = ∑ x ∈ S, f x := by
  simp [ind, ite_mul, Finset.sum_ite_mem]

lemma sum_mul_ind (S : Finset ι) (f : ι → ZMod 2) : ∑ x, f x * ind S x = ∑ x ∈ S, f x := by
  simp [ind, mul_ite, Finset.sum_ite_mem]

lemma sum_eq_card (v : BVec ι) : ∑ x, v x = ((supp v).card : ZMod 2) := by
  conv_lhs => rw [← ind_supp v]
  simp [ind, Finset.sum_ite_mem]

end Gen

section Aff

abbrev V (n : ℕ) := Fin n → ZMod 2

lemma zadd_self (z : ZMod 2) : z + z = 0 := by revert z; decide

lemma vadd_self {n : ℕ} (a : V n) : a + a = 0 := funext fun i => zadd_self (a i)

lemma veq_of_add_eq_zero {n : ℕ} {a b : V n} (h : a + b = 0) : a = b := by
  have := congrArg (· + b) h
  simp only [add_assoc, vadd_self, add_zero, zero_add] at this
  exact this

lemma bvadd_self {α : Type*} (a : α → ZMod 2) : a + a = 0 := funext fun i => zadd_self (a i)

lemma bveq_of_add_eq_zero {α : Type*} {a b : α → ZMod 2} (h : a + b = 0) : a = b := by
  have := congrArg (· + b) h
  simp only [add_assoc, bvadd_self, add_zero, zero_add] at this
  exact this

def affFun {n : ℕ} (c0 : ZMod 2) (c : Fin n → ZMod 2) : BVec (V n) :=
  fun x => c0 + ∑ i, c i * x i

def affMap (n : ℕ) : (ZMod 2 × (Fin n → ZMod 2)) →ₗ[ZMod 2] BVec (V n) where
  toFun p := affFun p.1 p.2
  map_add' p q := by
    funext x
    simp only [affFun, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    ring
  map_smul' a p := by
    funext x
    simp only [affFun, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      Finset.mul_sum, mul_add, mul_assoc]

lemma affMap_apply {n : ℕ} (p : ZMod 2 × (Fin n → ZMod 2)) (x : V n) :
    affMap n p x = p.1 + ∑ i, p.2 i * x i := rfl

lemma mem_perp_aff {n : ℕ} (w : BVec (V n)) :
    w ∈ perp (LinearMap.range (affMap n)) ↔ (∑ x, w x = 0) ∧ ∀ i, ∑ x, x i * w x = 0 := by
  rw [mem_perp]
  constructor
  · intro h
    refine ⟨?_, fun i => ?_⟩
    · have := h (affMap n (1, 0)) ⟨_, rfl⟩
      simpa [affMap_apply, dotProduct] using this
    · have := h (affMap n (0, Pi.single i 1)) ⟨_, rfl⟩
      simpa [affMap_apply, dotProduct, Pi.single_apply] using this
  · rintro ⟨h1, h2⟩ y ⟨p, rfl⟩
    show ∑ x, (p.1 + ∑ i, p.2 i * x i) * w x = 0
    simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    rw [← Finset.mul_sum, h1, mul_zero, zero_add, Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro i _
    simp only [mul_assoc]
    rw [← Finset.mul_sum, h2 i, mul_zero]

lemma perp_aff_props {n : ℕ} (w : BVec (V n)) (hw : w ∈ perp (LinearMap.range (affMap n))) :
    ((supp w).card : ZMod 2) = 0 ∧ (supp w).sum id = 0 := by
  rw [mem_perp_aff] at hw
  obtain ⟨h1, h2⟩ := hw
  refine ⟨by rw [← sum_eq_card]; exact h1, ?_⟩
  funext i
  rw [Finset.sum_apply]
  simp only [id, Pi.zero_apply]
  rw [← h2 i]
  conv_rhs => rw [← ind_supp w]
  rw [sum_mul_ind]

lemma perp_aff_wt {n : ℕ} (w : BVec (V n)) (hw : w ∈ perp (LinearMap.range (affMap n)))
    (h0 : w ≠ 0) : 4 ≤ wt w := by
  obtain ⟨hc, hs⟩ := perp_aff_props w hw
  unfold wt
  by_contra hlt
  push Not at hlt
  have hne : supp w ≠ ∅ := fun h => h0 (eq_zero_of_supp w h)
  generalize hS : supp w = S at hc hs hne hlt
  interval_cases hk : S.card
  · exact hne (Finset.card_eq_zero.mp hk)
  · simp at hc
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hk
    rw [Finset.sum_pair hab] at hs
    exact hab (veq_of_add_eq_zero hs)
  · exact absurd hc (by decide)

end Aff

section Tess

lemma affMap_decomp {n : ℕ} (p : ZMod 2 × (Fin n → ZMod 2)) :
    affMap n p = p.1 • affMap n (1, 0) + ∑ i, p.2 i • affMap n (0, Pi.single i 1) := by
  funext x
  simp [affMap_apply, Finset.sum_apply, Pi.single_apply]

lemma ind_coord {n : ℕ} (i : Fin n) :
    ind (univ.filter fun x : V n => x i = 1) = affMap n (0, Pi.single i 1) := by
  funext x
  rw [affMap_apply]
  simp only [ind, mem_filter, mem_univ, true_and, Pi.single_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', zero_add]
  rcases zmod2_cases (x i) with h | h <;> simp [h]

lemma ind_even : ind (univ.filter fun x : TVert => ∑ i, x i = 0) = affMap 4 (1, fun _ => 1) := by
  funext x
  rw [affMap_apply]
  simp only [ind, mem_filter, mem_univ, true_and, one_mul]
  generalize ∑ i, x i = s
  rcases zmod2_cases s with h | h <;> simp [h]; decide

lemma tess_SX_eq : tesseract.SX = LinearMap.range (affMap 4) := by
  apply le_antisymm
  · show Submodule.span (ZMod 2) _ ≤ _
    rw [Submodule.span_le]
    intro v hv
    simp only [Set.mem_setOf_eq, List.mem_append, List.mem_map, List.mem_finRange, true_and,
      List.mem_singleton] at hv
    rcases hv with ⟨i, rfl⟩ | rfl
    · rw [ind_coord]; exact ⟨_, rfl⟩
    · rw [ind_even]; exact ⟨_, rfl⟩
  · have hc : ∀ i : Fin 4, affMap 4 (0, Pi.single i 1) ∈ tesseract.SX := by
      intro i
      rw [← ind_coord]
      apply Submodule.subset_span
      simp
    have he : affMap 4 (1, fun _ => 1) ∈ tesseract.SX := by
      rw [← ind_even]
      apply Submodule.subset_span
      simp
    have h1 : affMap 4 (1, 0) ∈ tesseract.SX := by
      have : affMap 4 (1, 0) = affMap 4 (1, fun _ => 1) - ∑ i, affMap 4 (0, Pi.single i 1) := by
        rw [affMap_decomp (1, fun _ => 1)]
        simp
      rw [this]
      exact sub_mem he (sum_mem fun i _ => hc i)
    rintro v ⟨p, rfl⟩
    rw [affMap_decomp]
    exact add_mem (Submodule.smul_mem _ _ h1) (sum_mem fun i _ => Submodule.smul_mem _ _ (hc i))

lemma tess_SZ_eq : tesseract.SZ = LinearMap.range (affMap 4) := tess_SX_eq

lemma affMap_injective (n : ℕ) : Function.Injective (affMap n) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro p hp
  have h0 : p.1 = 0 := by
    have := congrFun hp 0
    simpa [affMap_apply] using this
  have h1 : ∀ i, p.2 i = 0 := by
    intro i
    have := congrFun hp (Pi.single i 1)
    simpa [affMap_apply, h0, Pi.single_apply] using this
  ext
  · exact h0
  · exact h1 _

lemma finrank_aff (n : ℕ) : Module.finrank (ZMod 2) (LinearMap.range (affMap n)) = n + 1 := by
  rw [LinearMap.finrank_range_of_inj (affMap_injective n)]
  simp [Module.finrank_prod]
  ring

lemma aff4_selforth : ∀ p : ZMod 2 × (Fin 4 → ZMod 2),
    (∑ x : TVert, affMap 4 p x = 0) ∧ ∀ i, ∑ x : TVert, x i * affMap 4 p x = 0 := by
  simp only [affMap_apply, Fin.sum_univ_four]
  decide

lemma aff4_wt : ∀ p : ZMod 2 × (Fin 4 → ZMod 2), wt (affMap 4 p) ≠ 4 := by
  simp only [wt, supp, affMap_apply, Fin.sum_univ_four]
  decide

lemma finrank_bvec {ι : Type*} [Fintype ι] : Module.finrank (ZMod 2) (BVec ι) = Fintype.card ι :=
  Module.finrank_fintype_fun_eq_card (ZMod 2)

lemma dot_nondeg {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (dotProductBilin (ZMod 2) (ZMod 2) : LinearMap.BilinForm (ZMod 2) (BVec ι)).Nondegenerate := by
  constructor
  · intro m hm
    funext i
    have := hm (Pi.single i 1)
    simpa [dotProduct, Pi.single_apply] using this
  · intro m hm
    funext i
    have := hm (Pi.single i 1)
    simpa [dotProduct, Pi.single_apply] using this

lemma finrank_perp {ι : Type*} [Fintype ι] [DecidableEq ι] (Y : Submodule (ZMod 2) (BVec ι)) :
    Module.finrank (ZMod 2) (perp Y) = Fintype.card ι - Module.finrank (ZMod 2) Y := by
  unfold perp
  rw [LinearMap.BilinForm.finrank_orthogonal dot_nondeg, finrank_bvec]


end Tess

section Coupled

variable {σ κ : Type*} [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma joinVec_dot (a a' : BVec σ) (u u' : BVec κ) :
    joinVec a u ⬝ᵥ joinVec a' u' = a ⬝ᵥ a' + u ⬝ᵥ u' := by
  simp [joinVec, dotProduct, Fintype.sum_sum_type]

lemma matE_mulVec_join (M : Matrix σ κ (ZMod 2)) (N : Matrix κ σ (ZMod 2)) (a : BVec σ)
    (u : BVec κ) :
    matE M N *ᵥ joinVec a u = joinVec (a + M *ᵥ (N *ᵥ a + u)) (N *ᵥ a + u) := by
  unfold matE joinVec
  rw [Matrix.fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
  congr 1
  · rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.mulVec_add, Matrix.mulVec_mulVec]; abel
  · rw [Matrix.one_mulVec]

lemma matEinvT_mulVec_join (M : Matrix σ κ (ZMod 2)) (N : Matrix κ σ (ZMod 2)) (z : BVec σ)
    (y : BVec κ) :
    matEinvT M N *ᵥ joinVec z y = joinVec (z + Nᵀ *ᵥ y) (Mᵀ *ᵥ (z + Nᵀ *ᵥ y) + y) := by
  unfold matEinvT joinVec
  rw [Matrix.fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
  congr 1
  · rw [Matrix.one_mulVec]
  · rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.mulVec_add, Matrix.mulVec_mulVec]; abel

lemma joinVec_parts (x : BVec (σ ⊕ κ)) :
    joinVec (fun i => x (Sum.inl i)) (fun q => x (Sum.inr q)) = x := by
  funext j; cases j <;> rfl

lemma mem_prodSub (A : Submodule (ZMod 2) (BVec σ)) (B : Submodule (ZMod 2) (BVec κ))
    (x : BVec (σ ⊕ κ)) :
    x ∈ prodSub A B ↔ (fun i => x (Sum.inl i)) ∈ A ∧ (fun q => x (Sum.inr q)) ∈ B := by
  simp only [prodSub, Submodule.mem_inf, Submodule.mem_comap]
  rfl

lemma mem_prodSub_join (A : Submodule (ZMod 2) (BVec σ)) (B : Submodule (ZMod 2) (BVec κ))
    (a : BVec σ) (u : BVec κ) : joinVec a u ∈ prodSub A B ↔ a ∈ A ∧ u ∈ B := by
  rw [mem_prodSub]; rfl

lemma mem_coupledSX (S : CSSCode σ) (K : CSSCode κ) (M : Matrix σ κ (ZMod 2))
    (N : Matrix κ σ (ZMod 2)) (v : BVec (σ ⊕ κ)) :
    v ∈ (coupledCode S K M N).SX ↔ ∃ g ∈ S.SX, ∃ b ∈ K.SX, v = matE M N *ᵥ joinVec g b := by
  simp only [coupledCode, Submodule.mem_map, Matrix.mulVecLin_apply]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_prodSub] at hx
    exact ⟨_, hx.1, _, hx.2, by rw [joinVec_parts]⟩
  · rintro ⟨g, hg, b, hb, rfl⟩
    exact ⟨joinVec g b, (mem_prodSub_join _ _ _ _).mpr ⟨hg, hb⟩, rfl⟩

lemma mem_coupledSZ (S : CSSCode σ) (K : CSSCode κ) (M : Matrix σ κ (ZMod 2))
    (N : Matrix κ σ (ZMod 2)) (v : BVec (σ ⊕ κ)) :
    v ∈ (coupledCode S K M N).SZ ↔ ∃ z ∈ S.SZ, ∃ y ∈ K.SZ, v = matEinvT M N *ᵥ joinVec z y := by
  simp only [coupledCode, Submodule.mem_map, Matrix.mulVecLin_apply]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_prodSub] at hx
    exact ⟨_, hx.1, _, hx.2, by rw [joinVec_parts]⟩
  · rintro ⟨g, hg, b, hb, rfl⟩
    exact ⟨joinVec g b, (mem_prodSub_join _ _ _ _).mpr ⟨hg, hb⟩, rfl⟩

lemma memQX0 (S : CSSCode σ) (K : CSSCode κ) (M : Matrix σ κ (ZMod 2)) (v : BVec (σ ⊕ κ)) :
    v ∈ (coupledCode S K M 0).SX ↔ ∃ g ∈ S.SX, ∃ b ∈ K.SX, v = joinVec (g + M *ᵥ b) b := by
  rw [mem_coupledSX]
  simp only [matE_mulVec_join, Matrix.zero_mulVec, zero_add]

lemma memQZ0 (S : CSSCode σ) (K : CSSCode κ) (M : Matrix σ κ (ZMod 2)) (v : BVec (σ ⊕ κ)) :
    v ∈ (coupledCode S K M 0).SZ ↔ ∃ z ∈ S.SZ, ∃ y ∈ K.SZ, v = joinVec z (Mᵀ *ᵥ z + y) := by
  rw [mem_coupledSZ]
  simp only [matEinvT_mulVec_join, Matrix.transpose_zero, Matrix.zero_mulVec, add_zero]

lemma transpose_dot (M : Matrix σ κ (ZMod 2)) (z : BVec σ) (u : BVec κ) :
    (Mᵀ *ᵥ z) ⬝ᵥ u = z ⬝ᵥ (M *ᵥ u) := by
  rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]


lemma mat_add_self {m n : Type*} (A : Matrix m n (ZMod 2)) : A + A = 0 := by
  ext i j; simp only [Matrix.add_apply, Matrix.zero_apply]; exact CharTwo.add_self_eq_zero _

lemma FT_mul_E (M : Matrix σ κ (ZMod 2)) (N : Matrix κ σ (ZMod 2)) :
    (matEinvT M N)ᵀ * matE M N = 1 := by
  unfold matEinvT matE
  rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
  simp only [Matrix.transpose_one, Matrix.transpose_transpose, Matrix.transpose_add,
    Matrix.transpose_mul]
  rw [← Matrix.fromBlocks_one]
  congr 1
  · rw [Matrix.one_mul, add_assoc, mat_add_self, add_zero]
  · rw [Matrix.one_mul, Matrix.mul_one, mat_add_self]
  · rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc,
      mat_add_self]
  · rw [Matrix.mul_one, add_comm (1 : Matrix κ κ (ZMod 2)), ← add_assoc, mat_add_self, zero_add]

lemma E_mul_FT (M : Matrix σ κ (ZMod 2)) (N : Matrix κ σ (ZMod 2)) :
    matE M N * (matEinvT M N)ᵀ = 1 := mul_eq_one_comm.mp (FT_mul_E M N)

lemma F_mul_ET (M : Matrix σ κ (ZMod 2)) (N : Matrix κ σ (ZMod 2)) :
    matEinvT M N * (matE M N)ᵀ = 1 := by
  have := congrArg Matrix.transpose (E_mul_FT M N)
  rwa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one] at this

lemma ET_mul_F (M : Matrix σ κ (ZMod 2)) (N : Matrix κ σ (ZMod 2)) :
    (matE M N)ᵀ * matEinvT M N = 1 := mul_eq_one_comm.mp (F_mul_ET M N)

lemma mem_map_iff (Y : Submodule (ZMod 2) (BVec ι)) (A Ainv : Matrix ι ι (ZMod 2))
    (h1 : Ainv * A = 1) (h2 : A * Ainv = 1) (v : BVec ι) :
    v ∈ Y.map A.mulVecLin ↔ Ainv *ᵥ v ∈ Y := by
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]; exact hx
  · intro h
    exact ⟨_, h, by rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, h2, Matrix.one_mulVec]⟩

lemma mulVec_dot (A : Matrix ι ι (ZMod 2)) (u v : BVec ι) :
    (A *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (Aᵀ *ᵥ v) := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]

lemma mem_perp_map_iff (Y : Submodule (ZMod 2) (BVec ι)) (A : Matrix ι ι (ZMod 2)) (v : BVec ι) :
    v ∈ perp (Y.map A.mulVecLin) ↔ Aᵀ *ᵥ v ∈ perp Y := by
  rw [mem_perp, mem_perp]
  constructor
  · intro h y hy
    rw [← mulVec_dot]
    exact h _ (Submodule.mem_map_of_mem hy)
  · intro h w hw
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hw
    rw [Matrix.mulVecLin_apply, mulVec_dot]
    exact h y hy

lemma memQSX_iff (S : CSSCode σ) (K : CSSCode κ) (M : Matrix σ κ (ZMod 2))
    (N : Matrix κ σ (ZMod 2)) (v : BVec (σ ⊕ κ)) :
    v ∈ (coupledCode S K M N).SX ↔ (matEinvT M N)ᵀ *ᵥ v ∈ (S.prod K).SX :=
  mem_map_iff _ _ _ (FT_mul_E M N) (E_mul_FT M N) v

lemma memQSZ_iff (S : CSSCode σ) (K : CSSCode κ) (M : Matrix σ κ (ZMod 2))
    (N : Matrix κ σ (ZMod 2)) (v : BVec (σ ⊕ κ)) :
    v ∈ (coupledCode S K M N).SZ ↔ (matE M N)ᵀ *ᵥ v ∈ (S.prod K).SZ :=
  mem_map_iff _ _ _ (ET_mul_F M N) (F_mul_ET M N) v

lemma perpQSZ_iff (S : CSSCode σ) (K : CSSCode κ) (M : Matrix σ κ (ZMod 2))
    (N : Matrix κ σ (ZMod 2)) (v : BVec (σ ⊕ κ)) :
    v ∈ perp (coupledCode S K M N).SZ ↔ (matEinvT M N)ᵀ *ᵥ v ∈ perp (S.prod K).SZ :=
  mem_perp_map_iff _ _ v

lemma perpQSX_iff (S : CSSCode σ) (K : CSSCode κ) (M : Matrix σ κ (ZMod 2))
    (N : Matrix κ σ (ZMod 2)) (v : BVec (σ ⊕ κ)) :
    v ∈ perp (coupledCode S K M N).SX ↔ (matE M N)ᵀ *ᵥ v ∈ perp (S.prod K).SX :=
  mem_perp_map_iff _ _ v

lemma prod_valid (S : CSSCode σ) (K : CSSCode κ) (hS : S.IsValid) (hK : K.IsValid) :
    (S.prod K).IsValid := by
  intro x hx
  rw [mem_perp]
  intro y hy
  have hx' := (mem_prodSub _ _ x).mp hx
  have hy' := (mem_prodSub _ _ y).mp hy
  have e1 : (fun i => y (Sum.inl i)) ⬝ᵥ (fun i => x (Sum.inl i)) = 0 := hS hx'.1 _ hy'.1
  have e2 : (fun q => y (Sum.inr q)) ⬝ᵥ (fun q => x (Sum.inr q)) = 0 := hK hx'.2 _ hy'.2
  rw [← joinVec_parts x, ← joinVec_parts y, joinVec_dot, e1, e2, add_zero]

lemma Q_valid (S : CSSCode σ) (K : CSSCode κ) (hS : S.IsValid) (hK : K.IsValid)
    (M : Matrix σ κ (ZMod 2)) (N : Matrix κ σ (ZMod 2)) : (coupledCode S K M N).IsValid := by
  intro v hv
  rw [perpQSZ_iff]
  exact prod_valid S K hS hK ((memQSX_iff S K M N v).mp hv)

lemma finrank_map_inj (Y : Submodule (ZMod 2) (BVec ι)) (A Ainv : Matrix ι ι (ZMod 2))
    (h : Ainv * A = 1) :
    Module.finrank (ZMod 2) (Y.map A.mulVecLin) = Module.finrank (ZMod 2) Y := by
  have hinj : Function.Injective A.mulVecLin := by
    intro x y hxy
    have := congrArg (fun w => Ainv *ᵥ w) hxy
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, h, Matrix.one_mulVec] at this
    exact this
  exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj Y)).symm

def prodSubEquiv (A : Submodule (ZMod 2) (BVec σ)) (B : Submodule (ZMod 2) (BVec κ)) :
    prodSub A B ≃ₗ[ZMod 2] (A × B) where
  toFun x := (⟨fun i => x.1 (Sum.inl i), ((mem_prodSub A B x.1).mp x.2).1⟩,
              ⟨fun q => x.1 (Sum.inr q), ((mem_prodSub A B x.1).mp x.2).2⟩)
  invFun p := ⟨joinVec p.1.1 p.2.1, (mem_prodSub_join A B _ _).mpr ⟨p.1.2, p.2.2⟩⟩
  map_add' x y := rfl
  map_smul' c x := rfl
  left_inv x := by
    apply Subtype.ext
    funext j
    cases j <;> rfl
  right_inv p := rfl

lemma finrank_prodSub (A : Submodule (ZMod 2) (BVec σ)) (B : Submodule (ZMod 2) (BVec κ)) :
    Module.finrank (ZMod 2) (prodSub A B) =
      Module.finrank (ZMod 2) A + Module.finrank (ZMod 2) B := by
  rw [LinearEquiv.finrank_eq (prodSubEquiv A B), Module.finrank_prod]

lemma numLogical_coupled (S : CSSCode σ) (K : CSSCode κ) (hS : S.IsValid) (hK : K.IsValid)
    (M : Matrix σ κ (ZMod 2)) (N : Matrix κ σ (ZMod 2)) :
    (coupledCode S K M N).numLogical = S.numLogical + K.numLogical := by
  unfold CSSCode.numLogical
  rw [finrank_perp, finrank_perp, finrank_perp]
  have e1 : Module.finrank (ZMod 2) (coupledCode S K M N).SX =
      Module.finrank (ZMod 2) S.SX + Module.finrank (ZMod 2) K.SX := by
    rw [show (coupledCode S K M N).SX = (prodSub S.SX K.SX).map (matE M N).mulVecLin from rfl,
      finrank_map_inj _ _ _ (FT_mul_E M N), finrank_prodSub]
  have e2 : Module.finrank (ZMod 2) (coupledCode S K M N).SZ =
      Module.finrank (ZMod 2) S.SZ + Module.finrank (ZMod 2) K.SZ := by
    rw [show (coupledCode S K M N).SZ = (prodSub S.SZ K.SZ).map (matEinvT M N).mulVecLin from rfl,
      finrank_map_inj _ _ _ (ET_mul_F M N), finrank_prodSub]
  rw [e1, e2, Fintype.card_sum]
  have hS1 : Module.finrank (ZMod 2) S.SZ ≤ Fintype.card σ := by
    rw [← finrank_bvec]; exact Submodule.finrank_le _
  have hS2 : Module.finrank (ZMod 2) S.SX ≤ Fintype.card σ - Module.finrank (ZMod 2) S.SZ := by
    rw [← finrank_perp]; exact Submodule.finrank_mono hS
  have hK1 : Module.finrank (ZMod 2) K.SZ ≤ Fintype.card κ := by
    rw [← finrank_bvec]; exact Submodule.finrank_le _
  have hK2 : Module.finrank (ZMod 2) K.SX ≤ Fintype.card κ - Module.finrank (ZMod 2) K.SZ := by
    rw [← finrank_perp]; exact Submodule.finrank_mono hK
  omega


end Coupled

section Cube

lemma wt_join {σ κ : Type*} [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ]
    (v : BVec (σ ⊕ κ)) :
    wt v = wt (fun i => v (Sum.inl i)) + wt (fun q => v (Sum.inr q)) := by
  simp only [wt, supp, Finset.card_filter]
  rw [Fintype.sum_sum_type]

lemma wt_add_le {α : Type*} [Fintype α] [DecidableEq α] (u w : BVec α) :
    wt (u + w) ≤ wt u + wt w := by
  unfold wt
  calc (supp (u + w)).card ≤ (supp u ∪ supp w).card := by
        apply card_le_card
        intro x hx
        simp only [supp, mem_filter, mem_univ, true_and, mem_union, Pi.add_apply] at hx ⊢
        by_contra h
        push Not at h
        apply hx
        rw [h.1, h.2, add_zero]
    _ ≤ _ := card_union_le _ _

def one3 : BVec CVert := fun _ => 1

abbrev C1 : Submodule (ZMod 2) (BVec CVert) := Submodule.span (ZMod 2) {one3}
abbrev RM13 : Submodule (ZMod 2) (BVec CVert) := LinearMap.range (affMap 3)

lemma cube_SX_eq : cubeSeed.SX = C1 := by
  show Submodule.span (ZMod 2) {v | v ∈ [fun _ => (1 : ZMod 2)]} = _
  congr 1
  ext v
  simp only [Set.mem_setOf_eq, List.mem_singleton, Set.mem_singleton_iff]
  exact Iff.rfl

lemma one3_eq : one3 = affMap 3 (1, 0) := by funext x; simp [one3, affMap_apply]

lemma cube_SZ_eq : cubeSeed.SZ = RM13 := by
  apply le_antisymm
  · show Submodule.span (ZMod 2) _ ≤ _
    rw [Submodule.span_le]
    intro v hv
    simp only [Set.mem_setOf_eq, List.mem_cons, List.mem_map, List.mem_finRange, true_and] at hv
    rcases hv with rfl | ⟨j, rfl⟩
    · exact ⟨(1, 0), by funext x; simp [affMap_apply]⟩
    · rw [ind_coord]; exact ⟨_, rfl⟩
  · have hc : ∀ j : Fin 3, affMap 3 (0, Pi.single j 1) ∈ cubeSeed.SZ := by
      intro j
      rw [← ind_coord]
      apply Submodule.subset_span
      simp
    have h1 : affMap 3 (1, 0) ∈ cubeSeed.SZ := by
      rw [← one3_eq]
      apply Submodule.subset_span
      simp only [Set.mem_setOf_eq, List.mem_cons]
      left
      rfl
    rintro v ⟨p, rfl⟩
    rw [affMap_decomp]
    exact add_mem (Submodule.smul_mem _ _ h1) (sum_mem fun i _ => Submodule.smul_mem _ _ (hc i))

lemma kern_SX : dualCubeKernel.SX = RM13 := cube_SZ_eq
lemma kern_SZ : dualCubeKernel.SZ = C1 := cube_SX_eq

lemma mem_perp_C1 (v : BVec CVert) : v ∈ perp C1 ↔ ∑ x, v x = 0 := by
  rw [mem_perp]
  constructor
  · intro h
    have := h one3 (Submodule.mem_span_singleton_self _)
    simpa [one3, dotProduct] using this
  · intro h y hy
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
    simp [one3, dotProduct, ← Finset.mul_sum, h]

lemma aff3_selforth : ∀ p : ZMod 2 × (Fin 3 → ZMod 2),
    (∑ x : CVert, affMap 3 p x = 0) ∧ ∀ i, ∑ x : CVert, x i * affMap 3 p x = 0 := by
  simp only [affMap_apply, Fin.sum_univ_three]
  decide

lemma aff3_wt : ∀ p : ZMod 2 × (Fin 3 → ZMod 2), wt (affMap 3 p) ≠ 2 := by
  simp only [wt, supp, affMap_apply, Fin.sum_univ_three]
  decide

lemma one3_perp : one3 ∈ perp RM13 := by
  rw [mem_perp_aff]; unfold one3; decide

lemma cube_valid : cubeSeed.IsValid := by
  show cubeSeed.SX ≤ perp cubeSeed.SZ
  rw [cube_SX_eq, cube_SZ_eq, Submodule.span_le, Set.singleton_subset_iff]
  exact one3_perp

lemma kern_valid : dualCubeKernel.IsValid := by
  show dualCubeKernel.SX ≤ perp dualCubeKernel.SZ
  rw [kern_SX, kern_SZ]
  rintro v ⟨p, rfl⟩
  rw [mem_perp_C1]
  exact (aff3_selforth p).1

lemma finrank_C1 : Module.finrank (ZMod 2) C1 = 1 := by
  apply finrank_span_singleton
  intro h
  have := congrFun h 0
  simp [one3] at this

lemma cube_numLogical : cubeSeed.numLogical = 3 := by
  unfold CSSCode.numLogical
  rw [finrank_perp, cube_SZ_eq, cube_SX_eq, finrank_aff, finrank_C1]
  simp

lemma kern_numLogical : dualCubeKernel.numLogical = 3 := by
  unfold CSSCode.numLogical
  rw [finrank_perp, kern_SZ, kern_SX, finrank_aff, finrank_C1]
  simp

lemma cube_dX : cubeSeed.dX = 4 := by
  apply le_antisymm
  · have h1 : affMap 3 (0, Pi.single 0 1) ∈ perp cubeSeed.SZ := by
      rw [cube_SZ_eq, mem_perp_aff]; exact aff3_selforth _
    have h2 : affMap 3 (0, Pi.single 0 1) ∉ cubeSeed.SX := by
      rw [cube_SX_eq]
      intro h
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h
      have e1 := congrFun hc 0
      have e2 := congrFun hc (Pi.single 0 1)
      simp [one3, affMap_apply, Pi.single_apply] at e1 e2
      rw [e1] at e2
      exact zero_ne_one e2
    have hw : wt (affMap 3 (0, Pi.single 0 1)) = 4 := by
      simp only [wt, supp, affMap_apply, Fin.sum_univ_three]; decide
    calc cubeSeed.dX ≤ (wt (affMap 3 (0, Pi.single 0 1)) : ℕ∞) := iInf₂_le _ ⟨h1, h2⟩
      _ = 4 := by rw [hw]; rfl
  · apply le_iInf₂
    intro v hv
    obtain ⟨h1, h2⟩ := hv
    rw [cube_SZ_eq] at h1
    have h0 : v ≠ 0 := fun h => h2 (h ▸ Submodule.zero_mem _)
    exact_mod_cast perp_aff_wt v h1 h0

def w2 : BVec CVert := ind {![0, 0, 0], ![0, 0, 1]}

lemma cube_dZ : cubeSeed.dZ = 2 := by
  apply le_antisymm
  · have h1 : w2 ∈ perp cubeSeed.SX := by rw [cube_SX_eq, mem_perp_C1]; unfold w2 ind; decide
    have hw : wt w2 = 2 := by unfold w2 wt supp ind; decide
    have h2 : w2 ∉ cubeSeed.SZ := by
      rw [cube_SZ_eq]
      rintro ⟨p, hp⟩
      apply aff3_wt p
      rw [hp, hw]
    calc cubeSeed.dZ ≤ (wt w2 : ℕ∞) := iInf₂_le _ ⟨h1, h2⟩
      _ = 2 := by rw [hw]; rfl
  · apply le_iInf₂
    intro v hv
    obtain ⟨h1, h2⟩ := hv
    rw [cube_SX_eq, mem_perp_C1, sum_eq_card] at h1
    have h0 : v ≠ 0 := fun h => h2 (h ▸ Submodule.zero_mem _)
    have hpos : 0 < wt v := by
      unfold wt
      rw [Finset.card_pos]
      by_contra hc
      rw [Finset.not_nonempty_iff_eq_empty] at hc
      exact h0 (eq_zero_of_supp v hc)
    have hne1 : wt v ≠ 1 := by
      intro h
      unfold wt at h
      rw [h] at h1
      simp at h1
    have : 2 ≤ wt v := by omega
    exact_mod_cast this

end Cube

section ToT

abbrev RM14 : Submodule (ZMod 2) (BVec TVert) := LinearMap.range (affMap 4)

lemma toT_X1 : ∀ (c : ZMod 2) (p : ZMod 2 × (Fin 3 → ZMod 2)),
    (fun x => joinVec (c • one3 + affMap 3 p) (affMap 3 p) (tessFromCoupled x)) =
      affMap 4 (c + p.1, ![p.2 0, p.2 1, p.2 2, c]) := by
  intro c p
  funext x
  unfold tessFromCoupled
  rcases zmod2_cases (x 3) with h | h
  · simp [h, joinVec, one3, affMap_apply, Fin.sum_univ_three, Fin.sum_univ_four]
    first | done | (ring_nf; done) | (ring_nf; reduce_mod_char)
  · simp [h, joinVec, one3, affMap_apply, Fin.sum_univ_three, Fin.sum_univ_four]
    first | done | (ring_nf; done) | (ring_nf; reduce_mod_char)

lemma toT_X2 : ∀ q : ZMod 2 × (Fin 4 → ZMod 2),
    (fun x => joinVec (q.2 3 • one3 + affMap 3 (q.1 + q.2 3, ![q.2 0, q.2 1, q.2 2]))
      (affMap 3 (q.1 + q.2 3, ![q.2 0, q.2 1, q.2 2])) (tessFromCoupled x)) = affMap 4 q := by
  intro q
  funext x
  unfold tessFromCoupled
  rcases zmod2_cases (x 3) with h | h
  · simp [h, joinVec, one3, affMap_apply, Fin.sum_univ_three, Fin.sum_univ_four]
    first | done | (ring_nf; done) | (ring_nf; reduce_mod_char)
  · simp [h, joinVec, one3, affMap_apply, Fin.sum_univ_three, Fin.sum_univ_four]
    first | done | (ring_nf; done) | (ring_nf; reduce_mod_char)

lemma toT_Z1 : ∀ (p : ZMod 2 × (Fin 3 → ZMod 2)) (c : ZMod 2),
    (fun x => joinVec (affMap 3 p) (affMap 3 p + c • one3) (tessFromCoupled x)) =
      affMap 4 (p.1, ![p.2 0, p.2 1, p.2 2, c]) := by
  intro p c
  funext x
  unfold tessFromCoupled
  rcases zmod2_cases (x 3) with h | h
  · simp [h, joinVec, one3, affMap_apply, Fin.sum_univ_three, Fin.sum_univ_four]
    first | done | (ring_nf; done) | (ring_nf; reduce_mod_char)
  · simp [h, joinVec, one3, affMap_apply, Fin.sum_univ_three, Fin.sum_univ_four]
    first | done | (ring_nf; done) | (ring_nf; reduce_mod_char)

lemma toT_Z2 : ∀ q : ZMod 2 × (Fin 4 → ZMod 2),
    (fun x => joinVec (affMap 3 (q.1, ![q.2 0, q.2 1, q.2 2]))
      (affMap 3 (q.1, ![q.2 0, q.2 1, q.2 2]) + q.2 3 • one3) (tessFromCoupled x)) =
      affMap 4 q := by
  intro q
  funext x
  unfold tessFromCoupled
  rcases zmod2_cases (x 3) with h | h
  · simp [h, joinVec, one3, affMap_apply, Fin.sum_univ_three, Fin.sum_univ_four]
    first | done | (ring_nf; done) | (ring_nf; reduce_mod_char)
  · simp [h, joinVec, one3, affMap_apply, Fin.sum_univ_three, Fin.sum_univ_four]
    first | done | (ring_nf; done) | (ring_nf; reduce_mod_char)

lemma toT_eq : toTesseract (coupledCode cubeSeed dualCubeKernel 1 0) = tesseract := by
  have hX : (coupledCode cubeSeed dualCubeKernel 1 0).SX.map
      (LinearMap.funLeft (ZMod 2) (ZMod 2) tessFromCoupled) = tesseract.SX := by
    rw [tess_SX_eq]
    ext v
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [memQX0, cube_SX_eq, kern_SX] at hw
      obtain ⟨g, hg, b, ⟨p, rfl⟩, rfl⟩ := hw
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hg
      refine ⟨(c + p.1, ![p.2 0, p.2 1, p.2 2, c]), ?_⟩
      rw [Matrix.one_mulVec, ← toT_X1 c p]
      rfl
    · rintro ⟨q, rfl⟩
      refine ⟨joinVec (q.2 3 • one3 + affMap 3 (q.1 + q.2 3, ![q.2 0, q.2 1, q.2 2]))
        (affMap 3 (q.1 + q.2 3, ![q.2 0, q.2 1, q.2 2])), ?_, ?_⟩
      · rw [memQX0, cube_SX_eq, kern_SX]
        exact ⟨_, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _), _, ⟨_, rfl⟩,
          by rw [Matrix.one_mulVec]⟩
      · rw [← toT_X2 q]
        rfl
  have hZ : (coupledCode cubeSeed dualCubeKernel 1 0).SZ.map
      (LinearMap.funLeft (ZMod 2) (ZMod 2) tessFromCoupled) = tesseract.SZ := by
    rw [tess_SZ_eq]
    ext v
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [memQZ0, cube_SZ_eq, kern_SZ] at hw
      obtain ⟨z, ⟨p, rfl⟩, y, hy, rfl⟩ := hw
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
      refine ⟨(p.1, ![p.2 0, p.2 1, p.2 2, c]), ?_⟩
      rw [Matrix.transpose_one, Matrix.one_mulVec, ← toT_Z1 p c]
      rfl
    · rintro ⟨q, rfl⟩
      refine ⟨joinVec (affMap 3 (q.1, ![q.2 0, q.2 1, q.2 2]))
        (affMap 3 (q.1, ![q.2 0, q.2 1, q.2 2]) + q.2 3 • one3), ?_, ?_⟩
      · rw [memQZ0, cube_SZ_eq, kern_SZ]
        exact ⟨_, ⟨_, rfl⟩, _, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _),
          by rw [Matrix.transpose_one, Matrix.one_mulVec]⟩
      · rw [← toT_Z2 q]
        rfl
  unfold toTesseract
  rw [hX, hZ]

end ToT

section Twist

def eab (a b : CVert) : BVec CVert := fun q => if q = a ∨ q = b then 1 else 0

lemma supp_eab (a b : CVert) : supp (eab a b) = {a, b} := by
  ext q
  simp [supp, eab]
  tauto

lemma wt_eab (a b : CVert) (hab : a ≠ b) : wt (eab a b) = 2 := by
  rw [wt, supp_eab, card_pair hab]

lemma eab_sum (a b : CVert) (hab : a ≠ b) : one3 ⬝ᵥ eab a b = 0 := by
  have : one3 ⬝ᵥ eab a b = ∑ x, eab a b x := by simp [one3, dotProduct]
  rw [this, sum_eq_card, supp_eab, card_pair hab]
  rfl

lemma twist_mulVec (a b : CVert) (v : BVec CVert) :
    twistAB a b *ᵥ v = fun q => if q = a ∨ q = b then v a else 0 := by
  funext q
  simp only [twistAB, mulVec, dotProduct, Matrix.of_apply]
  by_cases hq : q = a ∨ q = b
  · simp [hq]
  · simp [hq]

lemma twist_one (a b : CVert) : twistAB a b *ᵥ one3 = eab a b := by
  rw [twist_mulVec]
  funext q
  simp [eab, one3]

lemma twistT_mulVec (a b : CVert) (hab : a ≠ b) (y : BVec CVert) :
    (twistAB a b)ᵀ *ᵥ y = fun i => if i = a then y a + y b else 0 := by
  funext i
  simp only [twistAB, mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply]
  by_cases hi : i = a
  · simp only [hi, true_and, if_true, ite_mul, one_mul, zero_mul]
    rw [← Finset.sum_filter]
    have : (univ.filter fun q : CVert => q = a ∨ q = b) = {a, b} := by
      ext q
      simp
    rw [this, Finset.sum_pair hab]
  · simp [hi]

lemma twistT_C1 (a b : CVert) (hab : a ≠ b) (c : ZMod 2) :
    (twistAB a b)ᵀ *ᵥ (c • one3) = 0 := by
  rw [twistT_mulVec a b hab]
  funext i
  simp [one3, zadd_self]

lemma twist_SZ (a b : CVert) (hab : a ≠ b) :
    (coupledCode cubeSeed dualCubeKernel 1 (twistAB a b)).SZ =
      (coupledCode cubeSeed dualCubeKernel 1 0).SZ := by
  have key : ∀ z, ∀ y ∈ dualCubeKernel.SZ,
      matEinvT 1 (twistAB a b) *ᵥ joinVec z y = matEinvT 1 0 *ᵥ joinVec z y := by
    intro z y hy
    rw [kern_SZ] at hy
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [matEinvT_mulVec_join, matEinvT_mulVec_join, twistT_C1 a b hab c]
    simp
  ext v
  rw [mem_coupledSZ, mem_coupledSZ]
  constructor
  · rintro ⟨z, hz, y, hy, rfl⟩
    exact ⟨z, hz, y, hy, key z y hy⟩
  · rintro ⟨z, hz, y, hy, rfl⟩
    exact ⟨z, hz, y, hy, (key z y hy).symm⟩

lemma twQX_mem (a b : CVert) (v : BVec (CVert ⊕ CVert)) :
    v ∈ (coupledCode cubeSeed dualCubeKernel 1 (twistAB a b)).SX ↔
      ∃ c : ZMod 2, ∃ u ∈ RM13, v = joinVec (c • one3 + (c • eab a b + u)) (c • eab a b + u) := by
  rw [mem_coupledSX, cube_SX_eq, kern_SX]
  constructor
  · rintro ⟨g, hg, u, hu, rfl⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hg
    refine ⟨c, u, hu, ?_⟩
    rw [matE_mulVec_join, Matrix.one_mulVec, Matrix.mulVec_smul, twist_one]
  · rintro ⟨c, u, hu, rfl⟩
    refine ⟨c • one3, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _), u, hu, ?_⟩
    rw [matE_mulVec_join, Matrix.one_mulVec, Matrix.mulVec_smul, twist_one]

lemma twQZ_mem (a b : CVert) (hab : a ≠ b) (v : BVec (CVert ⊕ CVert)) :
    v ∈ (coupledCode cubeSeed dualCubeKernel 1 (twistAB a b)).SZ ↔
      ∃ z ∈ RM13, ∃ c : ZMod 2, v = joinVec z (z + c • one3) := by
  rw [twist_SZ a b hab, memQZ0, cube_SZ_eq, kern_SZ]
  constructor
  · rintro ⟨z, hz, y, hy, rfl⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
    exact ⟨z, hz, c, by rw [Matrix.transpose_one, Matrix.one_mulVec]⟩
  · rintro ⟨z, hz, c, rfl⟩
    exact ⟨z, hz, c • one3, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _),
      by rw [Matrix.transpose_one, Matrix.one_mulVec]⟩

lemma twist_SX_ne (a b : CVert) (hab : a ≠ b) :
    (coupledCode cubeSeed dualCubeKernel 1 (twistAB a b)).SX ≠
      (coupledCode cubeSeed dualCubeKernel 1 0).SX := by
  intro h
  have hw : joinVec (one3 + eab a b) (eab a b) ∈
      (coupledCode cubeSeed dualCubeKernel 1 (twistAB a b)).SX :=
    (twQX_mem a b _).mpr ⟨1, 0, Submodule.zero_mem _, by simp⟩
  rw [h, memQX0, kern_SX] at hw
  obtain ⟨g, _, u, ⟨p, rfl⟩, he⟩ := hw
  have hR : eab a b = affMap 3 p := by
    funext q
    have := congrFun he (Sum.inr q)
    simpa [joinVec] using this
  exact aff3_wt p (hR ▸ wt_eab a b hab)

lemma twZ_perp (a b : CVert) (hab : a ≠ b) (v : BVec (CVert ⊕ CVert))
    (hv : v ∈ perp (coupledCode cubeSeed dualCubeKernel 1 (twistAB a b)).SZ) :
    ((fun i => v (Sum.inl i)) + (fun q => v (Sum.inr q))) ∈ perp RM13 ∧
      ∑ q, v (Sum.inr q) = 0 := by
  rw [mem_perp] at hv
  constructor
  · rw [mem_perp]
    intro z hz
    have := hv (joinVec z z) ((twQZ_mem a b hab _).mpr ⟨z, hz, 0, by simp⟩)
    rw [← joinVec_parts v, joinVec_dot] at this
    rw [dotProduct_add]
    exact this
  · have := hv (joinVec 0 one3) ((twQZ_mem a b hab _).mpr ⟨0, Submodule.zero_mem _, 1, by simp⟩)
    rw [← joinVec_parts v, joinVec_dot] at this
    simpa [one3, dotProduct] using this

lemma twX_perp (a b : CVert) (v : BVec (CVert ⊕ CVert))
    (hv : v ∈ perp (coupledCode cubeSeed dualCubeKernel 1 (twistAB a b)).SX) :
    ((fun i => v (Sum.inl i)) + (fun q => v (Sum.inr q))) ∈ perp RM13 ∧
      ((fun i => v (Sum.inl i)) = (fun q => v (Sum.inr q)) → ∑ q, v (Sum.inl q) = 0) := by
  rw [mem_perp] at hv
  constructor
  · rw [mem_perp]
    intro u hu
    have := hv (joinVec u u) ((twQX_mem a b _).mpr ⟨0, u, hu, by simp⟩)
    rw [← joinVec_parts v, joinVec_dot] at this
    rw [dotProduct_add]
    exact this
  · intro hLR
    have := hv (joinVec (one3 + eab a b) (eab a b))
      ((twQX_mem a b _).mpr ⟨1, 0, Submodule.zero_mem _, by simp⟩)
    rw [← joinVec_parts v, joinVec_dot, ← hLR, add_dotProduct, add_assoc, zadd_self,
      add_zero] at this
    simpa [one3, dotProduct] using this

lemma tw_lb (v : BVec (CVert ⊕ CVert))
    (h1 : ((fun i => v (Sum.inl i)) + (fun q => v (Sum.inr q))) ∈ perp RM13)
    (h2 : (fun i => v (Sum.inl i)) = (fun q => v (Sum.inr q)) → ∑ q, v (Sum.inl q) = 0)
    (h0 : v ≠ 0) : 4 ≤ wt v := by
  by_contra hlt
  push Not at hlt
  have hw := wt_join v
  have hLR : (fun i => v (Sum.inl i)) + (fun q => v (Sum.inr q)) = 0 := by
    by_contra hne
    have h4 := perp_aff_wt _ h1 hne
    have h5 := wt_add_le (fun i => v (Sum.inl i)) (fun q => v (Sum.inr q))
    omega
  have hEq : (fun i => v (Sum.inl i)) = (fun q => v (Sum.inr q)) := bveq_of_add_eq_zero hLR
  have hs := h2 hEq
  have hs' : ((supp (fun i => v (Sum.inl i))).card : ZMod 2) = 0 := by
    rw [← sum_eq_card]; exact hs
  have hle : wt (fun i => v (Sum.inl i)) ≤ 1 := by
    rw [← hEq] at hw
    omega
  have h00 : wt (fun i => v (Sum.inl i)) = 0 := by
    unfold wt at hle ⊢
    interval_cases h : (supp (fun i => v (Sum.inl i))).card
    · rfl
    · simp at hs'
  have hs0 : (fun i => v (Sum.inl i)) = 0 := eq_zero_of_supp _ (Finset.card_eq_zero.mp h00)
  have hk0 : (fun q => v (Sum.inr q)) = 0 := hEq ▸ hs0
  apply h0
  funext z
  cases z with
  | inl x => exact congrFun hs0 x
  | inr x => exact congrFun hk0 x

lemma pw_perpZ (a b : CVert) (hab : a ≠ b) :
    joinVec (eab a b) (eab a b) ∈
      perp (coupledCode cubeSeed dualCubeKernel 1 (twistAB a b)).SZ := by
  rw [mem_perp]
  intro y hy
  obtain ⟨z, _, c, rfl⟩ := (twQZ_mem a b hab y).mp hy
  rw [joinVec_dot, add_dotProduct, smul_dotProduct, eab_sum a b hab, smul_zero, add_zero,
    zadd_self]

lemma pw_perpX (a b : CVert) (hab : a ≠ b) :
    joinVec (eab a b) (eab a b) ∈
      perp (coupledCode cubeSeed dualCubeKernel 1 (twistAB a b)).SX := by
  rw [mem_perp]
  intro y hy
  obtain ⟨c, u, _, rfl⟩ := (twQX_mem a b y).mp hy
  rw [joinVec_dot, add_dotProduct, smul_dotProduct, eab_sum a b hab, smul_zero, zero_add,
    zadd_self]

lemma pw_notZ (a b : CVert) (hab : a ≠ b) :
    joinVec (eab a b) (eab a b) ∉ (coupledCode cubeSeed dualCubeKernel 1 (twistAB a b)).SZ := by
  rw [twQZ_mem a b hab]
  rintro ⟨z, ⟨p, rfl⟩, c, he⟩
  have hL : eab a b = affMap 3 p := by
    funext i
    have := congrFun he (Sum.inl i)
    simpa [joinVec] using this
  exact aff3_wt p (hL ▸ wt_eab a b hab)

lemma pw_notX (a b : CVert) (hab : a ≠ b) :
    joinVec (eab a b) (eab a b) ∉ (coupledCode cubeSeed dualCubeKernel 1 (twistAB a b)).SX := by
  rw [twQX_mem]
  rintro ⟨c, u, hu, he⟩
  have hL : eab a b = c • one3 + (c • eab a b + u) := by
    funext i
    have := congrFun he (Sum.inl i)
    simpa [joinVec] using this
  have hR : eab a b = c • eab a b + u := by
    funext i
    have := congrFun he (Sum.inr i)
    simpa [joinVec] using this
  rw [← hR] at hL
  have h1 : c • one3 = 0 := by
    have := congrArg (· + eab a b) hL
    simp only [add_assoc, bvadd_self, add_zero] at this
    exact this.symm
  have hc : c = 0 := by
    have := congrFun h1 0
    simpa [one3] using this
  rw [hc, zero_smul, zero_add] at hR
  obtain ⟨p, rfl⟩ := hu
  exact aff3_wt p (hR ▸ wt_eab a b hab)

lemma pw_wt (a b : CVert) (hab : a ≠ b) : wt (joinVec (eab a b) (eab a b)) = 4 := by
  rw [wt_join]
  show wt (eab a b) + wt (eab a b) = 4
  rw [wt_eab a b hab]

lemma tw_dist (a b : CVert) (hab : a ≠ b) :
    (coupledCode cubeSeed dualCubeKernel 1 (twistAB a b)).dist = 4 := by
  have hX : (coupledCode cubeSeed dualCubeKernel 1 (twistAB a b)).dX = 4 := by
    apply le_antisymm
    · calc _ ≤ (wt (joinVec (eab a b) (eab a b)) : ℕ∞) :=
            iInf₂_le _ ⟨pw_perpZ a b hab, pw_notX a b hab⟩
        _ = 4 := by rw [pw_wt a b hab]; rfl
    · apply le_iInf₂
      intro v hv
      obtain ⟨h1, h2⟩ := hv
      have hp := twZ_perp a b hab v h1
      have h0 : v ≠ 0 := fun h => h2 (h ▸ Submodule.zero_mem _)
      have : 4 ≤ wt v := tw_lb v hp.1 (fun hLR => by
        have e : (∑ q, v (Sum.inl q)) = ∑ q, (fun i => v (Sum.inl i)) q := rfl
        rw [e, hLR]
        exact hp.2) h0
      exact_mod_cast this
  have hZ : (coupledCode cubeSeed dualCubeKernel 1 (twistAB a b)).dZ = 4 := by
    apply le_antisymm
    · calc _ ≤ (wt (joinVec (eab a b) (eab a b)) : ℕ∞) :=
            iInf₂_le _ ⟨pw_perpX a b hab, pw_notZ a b hab⟩
        _ = 4 := by rw [pw_wt a b hab]; rfl
    · apply le_iInf₂
      intro v hv
      obtain ⟨h1, h2⟩ := hv
      have hp := twX_perp a b v h1
      have h0 : v ≠ 0 := fun h => h2 (h ▸ Submodule.zero_mem _)
      exact_mod_cast tw_lb v hp.1 hp.2 h0
  rw [CSSCode.dist, hX, hZ, min_self]

def fj (j : Fin 3) : BVec CVert := affMap 3 (0, Pi.single j 1)

lemma fj_apply (j : Fin 3) (x : CVert) : fj j x = x j := by
  simp [fj, affMap_apply, Pi.single_apply]

def GX (a b : CVert) : Finset (BVec (CVert ⊕ CVert)) :=
  {joinVec (one3 + eab a b) (eab a b), joinVec (one3 + fj 0) (one3 + fj 0),
    joinVec (fj 0) (fj 0), joinVec (fj 1) (fj 1), joinVec (fj 2) (fj 2)}

def GZ : Finset (BVec (CVert ⊕ CVert)) :=
  {joinVec one3 0, joinVec 0 one3, joinVec (fj 0) (fj 0), joinVec (fj 1) (fj 1),
    joinVec (fj 2) (fj 2)}

lemma spanGX (a b : CVert) :
    Submodule.span (ZMod 2) (GX a b : Set (BVec (CVert ⊕ CVert))) =
      (coupledCode cubeSeed dualCubeKernel 1 (twistAB a b)).SX := by
  apply le_antisymm
  · rw [Submodule.span_le]
    intro g hg
    simp only [GX, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hg
    rw [SetLike.mem_coe, twQX_mem]
    rcases hg with rfl | rfl | rfl | rfl | rfl
    · exact ⟨1, 0, Submodule.zero_mem _, by simp⟩
    · refine ⟨0, one3 + fj 0, add_mem ⟨(1, 0), one3_eq.symm⟩ ⟨_, rfl⟩, by simp⟩
    · exact ⟨0, fj 0, ⟨_, rfl⟩, by simp⟩
    · exact ⟨0, fj 1, ⟨_, rfl⟩, by simp⟩
    · exact ⟨0, fj 2, ⟨_, rfl⟩, by simp⟩
  · intro v hv
    obtain ⟨c, u, ⟨p, rfl⟩, rfl⟩ := (twQX_mem a b v).mp hv
    have hmem : ∀ g ∈ GX a b,
        g ∈ Submodule.span (ZMod 2) (GX a b : Set (BVec (CVert ⊕ CVert))) :=
      fun g hg => Submodule.subset_span (by exact_mod_cast hg)
    have key : joinVec (c • one3 + (c • eab a b + affMap 3 p)) (c • eab a b + affMap 3 p) =
        c • joinVec (one3 + eab a b) (eab a b) +
        p.1 • (joinVec (one3 + fj 0) (one3 + fj 0) + joinVec (fj 0) (fj 0)) +
        p.2 0 • joinVec (fj 0) (fj 0) + p.2 1 • joinVec (fj 1) (fj 1) +
        p.2 2 • joinVec (fj 2) (fj 2) := by
      funext z
      cases z with
      | inl x =>
        simp [joinVec, one3, fj_apply, affMap_apply, Fin.sum_univ_three]
        first | done | (ring_nf; done) | (ring_nf; reduce_mod_char)
      | inr x =>
        simp [joinVec, one3, fj_apply, affMap_apply, Fin.sum_univ_three]
        first | done | (ring_nf; done) | (ring_nf; reduce_mod_char)
    rw [key]
    refine add_mem (add_mem (add_mem (add_mem (Submodule.smul_mem _ _ (hmem _ ?_))
      (Submodule.smul_mem _ _ (add_mem (hmem _ ?_) (hmem _ ?_))))
      (Submodule.smul_mem _ _ (hmem _ ?_))) (Submodule.smul_mem _ _ (hmem _ ?_)))
      (Submodule.smul_mem _ _ (hmem _ ?_)) <;> simp [GX]

lemma spanGZ (a b : CVert) (hab : a ≠ b) :
    Submodule.span (ZMod 2) (GZ : Set (BVec (CVert ⊕ CVert))) =
      (coupledCode cubeSeed dualCubeKernel 1 (twistAB a b)).SZ := by
  apply le_antisymm
  · rw [Submodule.span_le]
    intro g hg
    simp only [GZ, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hg
    rw [SetLike.mem_coe, twQZ_mem a b hab]
    rcases hg with rfl | rfl | rfl | rfl | rfl
    · exact ⟨one3, ⟨(1, 0), one3_eq.symm⟩, 1, by rw [one_smul, bvadd_self]⟩
    · exact ⟨0, Submodule.zero_mem _, 1, by simp⟩
    · exact ⟨fj 0, ⟨_, rfl⟩, 0, by simp⟩
    · exact ⟨fj 1, ⟨_, rfl⟩, 0, by simp⟩
    · exact ⟨fj 2, ⟨_, rfl⟩, 0, by simp⟩
  · intro v hv
    obtain ⟨z, ⟨p, rfl⟩, c, rfl⟩ := (twQZ_mem a b hab v).mp hv
    have hmem : ∀ g ∈ GZ, g ∈ Submodule.span (ZMod 2) (GZ : Set (BVec (CVert ⊕ CVert))) :=
      fun g hg => Submodule.subset_span (by exact_mod_cast hg)
    have key : joinVec (affMap 3 p) (affMap 3 p + c • one3) =
        p.1 • (joinVec one3 0 + joinVec 0 one3) + c • joinVec 0 one3 +
        p.2 0 • joinVec (fj 0) (fj 0) + p.2 1 • joinVec (fj 1) (fj 1) +
        p.2 2 • joinVec (fj 2) (fj 2) := by
      funext z
      cases z with
      | inl x =>
        simp [joinVec, one3, fj_apply, affMap_apply, Fin.sum_univ_three]
        first | done | (ring_nf; done) | (ring_nf; reduce_mod_char)
      | inr x =>
        simp [joinVec, one3, fj_apply, affMap_apply, Fin.sum_univ_three]
        first | done | (ring_nf; done) | (ring_nf; reduce_mod_char)
    rw [key]
    refine add_mem (add_mem (add_mem (add_mem (Submodule.smul_mem _ _
      (add_mem (hmem _ ?_) (hmem _ ?_))) (Submodule.smul_mem _ _ (hmem _ ?_)))
      (Submodule.smul_mem _ _ (hmem _ ?_))) (Submodule.smul_mem _ _ (hmem _ ?_)))
      (Submodule.smul_mem _ _ (hmem _ ?_)) <;> simp [GZ]

lemma wt_one3_eab : ∀ a b : CVert, a ≠ b → wt (one3 + eab a b) = 6 := by
  unfold one3 eab wt supp
  decide

lemma G_wt (a b : CVert) (hab : a ≠ b) : ∀ g ∈ GX a b ∪ GZ, wt g ≤ 8 := by
  intro g hg
  rw [Finset.mem_union] at hg
  simp only [GX, GZ, Finset.mem_insert, Finset.mem_singleton] at hg
  have hf : ∀ j : Fin 3, wt (fj j) = 4 := by
    unfold fj wt supp
    simp only [affMap_apply, Fin.sum_univ_three]
    decide
  have hf1 : wt (one3 + fj 0) = 4 := by
    unfold one3 fj wt supp
    simp only [Pi.add_apply, affMap_apply, Fin.sum_univ_three]
    decide
  have h13 : wt one3 = 8 := by unfold one3 wt supp; decide
  have h0 : wt (0 : BVec CVert) = 0 := by unfold wt supp; decide
  rcases hg with (rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl | rfl)
  · rw [wt_join]
    show wt (one3 + eab a b) + wt (eab a b) ≤ 8
    rw [wt_one3_eab a b hab, wt_eab a b hab]
  · rw [wt_join]
    show wt (one3 + fj 0) + wt (one3 + fj 0) ≤ 8
    rw [hf1]
  · rw [wt_join]; show wt (fj 0) + wt (fj 0) ≤ 8; rw [hf]
  · rw [wt_join]; show wt (fj 1) + wt (fj 1) ≤ 8; rw [hf]
  · rw [wt_join]; show wt (fj 2) + wt (fj 2) ≤ 8; rw [hf]
  · rw [wt_join]; show wt one3 + wt (0 : BVec CVert) ≤ 8; rw [h13, h0]
  · rw [wt_join]; show wt (0 : BVec CVert) + wt one3 ≤ 8; rw [h13, h0]
  · rw [wt_join]; show wt (fj 0) + wt (fj 0) ≤ 8; rw [hf]
  · rw [wt_join]; show wt (fj 1) + wt (fj 1) ≤ 8; rw [hf]
  · rw [wt_join]; show wt (fj 2) + wt (fj 2) ≤ 8; rw [hf]

lemma setF_card : ∀ i : CVert, (setF (1 : Matrix CVert CVert (ZMod 2)) i).card = 2 := by
  unfold setF
  decide

end Twist

end P2M_6eaae71a

open P2M_6eaae71a in
theorem solution :
    cubeSeed.dX = 4 ∧ cubeSeed.dZ = 2 ∧
    toTesseract (coupledCode cubeSeed dualCubeKernel 1 0) = tesseract ∧
    ∀ a b : CVert, a ≠ b →
      (coupledCode cubeSeed dualCubeKernel 1 (twistAB a b)).SZ =
          (coupledCode cubeSeed dualCubeKernel 1 0).SZ ∧
      (coupledCode cubeSeed dualCubeKernel 1 (twistAB a b)).SX ≠
          (coupledCode cubeSeed dualCubeKernel 1 0).SX ∧
      (coupledCode cubeSeed dualCubeKernel 1 (twistAB a b)).IsValid ∧
      (coupledCode cubeSeed dualCubeKernel 1 (twistAB a b)).numLogical = 6 ∧
      (coupledCode cubeSeed dualCubeKernel 1 (twistAB a b)).dist = 4 ∧
      (∃ GX GZ : Finset (BVec (CVert ⊕ CVert)),
        Submodule.span (ZMod 2) (GX : Set (BVec (CVert ⊕ CVert))) =
            (coupledCode cubeSeed dualCubeKernel 1 (twistAB a b)).SX ∧
        Submodule.span (ZMod 2) (GZ : Set (BVec (CVert ⊕ CVert))) =
            (coupledCode cubeSeed dualCubeKernel 1 (twistAB a b)).SZ ∧
        ∀ g ∈ GX ∪ GZ, wt g ≤ 8) ∧
      ∀ i : CVert, (setF (1 : Matrix CVert CVert (ZMod 2)) i).card = 2 := by
  refine ⟨cube_dX, cube_dZ, toT_eq, fun a b hab => ⟨twist_SZ a b hab, twist_SX_ne a b hab,
    Q_valid _ _ cube_valid kern_valid _ _, ?_, tw_dist a b hab,
    ⟨GX a b, GZ, spanGX a b, spanGZ a b hab, G_wt a b hab⟩, setF_card⟩⟩
  rw [numLogical_coupled _ _ cube_valid kern_valid, cube_numLogical, kern_numLogical]
