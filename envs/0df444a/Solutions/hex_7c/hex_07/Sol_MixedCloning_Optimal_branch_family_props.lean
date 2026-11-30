-- Prove2me | solution 1 for MixedCloning.Optimal.branch_family_props
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:21:35.589471+00:00
-- url     : https://prove2.me/submissions/9def9753-7b09-4076-88d6-f4afd73bba5c

import Definitions.hex_44.hex_fc.Def_MixedCloning_Optimal_Schur
import Theorems.hex_47.hex_37.Thm_MixedCloning_Optimal_q_schur_lemma
import Theorems.hex_6a.hex_9e.Thm_MixedCloning_Optimal_q_inequivalent
import Theorems.hex_d5.hex_19.Thm_MixedCloning_Optimal_schurModule_finrank
import Theorems.hex_ba.hex_c7.Thm_MixedCloning_Optimal_ssyt_branching

noncomputable section
open Matrix MeasureTheory
open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.Elementwise
attribute [local instance] Classical.propDecidable Classical.decEq
set_option linter.unusedSectionVars false

namespace MixedCloning.Optimal

namespace BR
open WithLp


/-! ### Rectangular cell tensors -/

def ctR (L : YoungDiagram) {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℂ) :
    Matrix (Cell L → Fin m) (Cell L → Fin n) ℂ := fun i j => ∏ c, X (i c) (j c)

theorem cellTensor_eq (L : YoungDiagram) {d : ℕ} (A : Op (Fin d)) :
    cellTensor L A = ctR L A := rfl

theorem ctR_mul (L : YoungDiagram) {k m n : ℕ} (X : Matrix (Fin k) (Fin m) ℂ)
    (Y : Matrix (Fin m) (Fin n) ℂ) : ctR L (X * Y) = ctR L X * ctR L Y := by
  ext x y
  simp only [ctR, Matrix.mul_apply]
  rw [Finset.prod_univ_sum]
  simp only [Fintype.piFinset_univ, Finset.prod_mul_distrib]

theorem ctR_one (L : YoungDiagram) {d : ℕ} : ctR L (1 : Matrix (Fin d) (Fin d) ℂ) = 1 := by
  ext x y
  simp only [ctR, Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

theorem ctR_conjTranspose (L : YoungDiagram) {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℂ) :
    ctR L Xᴴ = (ctR L X)ᴴ := by
  ext i j
  simp only [ctR, Matrix.conjTranspose_apply, star_prod]

theorem ctR_continuous (L : YoungDiagram) {m n : ℕ} :
    Continuous (fun X : Matrix (Fin m) (Fin n) ℂ => ctR L X) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  exact continuous_finsetProd _ fun c _ => (continuous_apply _).comp (continuous_apply _)

theorem cp_mul_ctR (L : YoungDiagram) {m n : ℕ} (p : Equiv.Perm (Cell L))
    (X : Matrix (Fin m) (Fin n) ℂ) :
    cellPermutation L m p * ctR L X = ctR L X * cellPermutation L n p := by
  ext y x
  simp only [Matrix.mul_apply, cellPermutation, ctR]
  rw [Fintype.sum_eq_single (y ∘ p) (fun b hb => by
        have hne : ¬ (y = b ∘ ⇑p.symm) := by
          rintro rfl; exact hb (by ext i; simp)
        simp [hne]),
      Fintype.sum_eq_single (x ∘ p.symm) (fun b hb => by simp [hb])]
  have h1 : y = (y ∘ p) ∘ ⇑p.symm := by ext i; simp
  rw [if_pos h1, if_pos rfl, one_mul, mul_one]
  refine Eq.trans ?_ (Equiv.prod_comp p (fun i => X (y i) ((x ∘ p.symm) i)))
  simp

theorem young_mul_ctR (L : YoungDiagram) {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℂ) :
    youngOperator L m * ctR L X = ctR L X * youngOperator L n := by
  simp only [youngOperator, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
    cp_mul_ctR]

theorem ctR_mem (L : YoungDiagram) {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℂ)
    {v : EuclideanSpace ℂ (Cell L → Fin n)} (hv : v ∈ schurModule L n) :
    Matrix.toEuclideanLin (ctR L X) v ∈ schurModule L m := by
  obtain ⟨u, rfl⟩ := hv
  refine ⟨Matrix.toEuclideanLin (ctR L X) u, ?_⟩
  simp only [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, young_mul_ctR]

/-! ### Orthonormal-basis matrices -/

section OB
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {W : Submodule ℂ (EuclideanSpace ℂ ι)}

def Bm (b : OrthonormalBasis κ ℂ W) : Matrix ι κ ℂ :=
  fun k j => ofLp (b j : EuclideanSpace ℂ ι) k

theorem inner_eq (x y : EuclideanSpace ℂ ι) :
    inner ℂ x y = ∑ k, star (ofLp x k) * ofLp y k := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  simp [mul_comm]

theorem BmH_Bm (b : OrthonormalBasis κ ℂ W) : (Bm b)ᴴ * Bm b = 1 := by
  ext i j
  have h := b.orthonormal
  rw [orthonormal_iff_ite] at h
  have h2 := h i j
  rw [Submodule.coe_inner, inner_eq] at h2
  rw [Matrix.one_apply, ← h2]
  simp [Bm, Matrix.mul_apply, Matrix.conjTranspose_apply]

theorem proj_col {o : Type} [Fintype o] (b : OrthonormalBasis κ ℂ W) (M : Matrix ι o ℂ)
    (hM : ∀ j, toLp 2 (fun k => M k j) ∈ W) : Bm b * ((Bm b)ᴴ * M) = M := by
  ext k j
  have h := b.sum_repr' ⟨_, hM j⟩
  have h2 := congrArg (fun x : W => ofLp (x : EuclideanSpace ℂ ι) k) h
  simp only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_inner, inner_eq] at h2
  rw [← h2]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Bm, WithLp.ofLp_sum,
    WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
  simp [RCLike.star_def]
  ring

end OB

/-! ### q as a compression -/

theorem q_eq (L : YoungDiagram) {d : ℕ} (b : SchurBasis L d) (A : Op (Fin d)) :
    q L b A = (Bm b)ᴴ * cellTensor L A * Bm b := by
  ext i j
  rw [q, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.coe_toBasis, OrthonormalBasis.repr_apply_apply]
  simp only [polynomialRepresentation, LinearMap.coe_comp, Function.comp_apply,
    Submodule.coe_subtype, ContinuousLinearMap.coe_coe,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left, inner_eq, Matrix.toLpLin_apply]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Bm, Matrix.mulVec, dotProduct,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
  ring

/-- columns of `ctR X * Bm c` lie in the Schur module. -/
theorem col_mem (L : YoungDiagram) {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℂ)
    (c : SchurBasis L n) (j : SchurIndex L n) :
    toLp 2 (fun k => (ctR L X * Bm c) k j) ∈ schurModule L m := by
  have := ctR_mem L X (c j).2
  convert this using 1
  rw [Matrix.toLpLin_apply]
  congr 1

theorem proj_ctR (L : YoungDiagram) {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℂ)
    (b : SchurBasis L m) (c : SchurBasis L n) :
    Bm b * ((Bm b)ᴴ * (ctR L X * Bm c)) = ctR L X * Bm c :=
  proj_col b _ (col_mem L X c)

theorem q_mul (L : YoungDiagram) {d : ℕ} (b : SchurBasis L d) (A B : Op (Fin d)) :
    q L b (A * B) = q L b A * q L b B := by
  rw [q_eq, q_eq, q_eq, cellTensor_eq, cellTensor_eq, cellTensor_eq, ctR_mul]
  have h := proj_ctR L B b b
  calc _ = (Bm b)ᴴ * (ctR L A * (ctR L B * Bm b)) := by simp only [Matrix.mul_assoc]
    _ = (Bm b)ᴴ * (ctR L A * (Bm b * ((Bm b)ᴴ * (ctR L B * Bm b)))) := by rw [h]
    _ = _ := by simp only [Matrix.mul_assoc]

theorem q_one (L : YoungDiagram) {d : ℕ} (b : SchurBasis L d) : q L b 1 = 1 := by
  rw [q_eq, cellTensor_eq, ctR_one, Matrix.mul_one, BmH_Bm]

theorem q_adj (L : YoungDiagram) {d : ℕ} (b : SchurBasis L d) (A : Op (Fin d)) :
    q L b Aᴴ = (q L b A)ᴴ := by
  rw [q_eq, q_eq, cellTensor_eq, cellTensor_eq, ctR_conjTranspose]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

theorem q_cont (L : YoungDiagram) {d : ℕ} (b : SchurBasis L d) :
    Continuous (fun A : Op (Fin d) => q L b A) := by
  have : (fun A : Op (Fin d) => q L b A) = fun A => (Bm b)ᴴ * ctR L A * Bm b :=
    funext fun A => q_eq L b A
  rw [this]
  exact (continuous_const.matrix_mul (ctR_continuous L)).matrix_mul continuous_const


/-! ### Row and column groups -/

def rowG (L : YoungDiagram) : Finset (Equiv.Perm (Cell L)) :=
  Finset.univ.filter (fun p : Equiv.Perm (Cell L) => ∀ c, (p c).val.1 = c.val.1)

def colG (L : YoungDiagram) : Finset (Equiv.Perm (Cell L)) :=
  Finset.univ.filter (fun p : Equiv.Perm (Cell L) => ∀ c, (p c).val.2 = c.val.2)

theorem young_apply (L : YoungDiagram) (n : ℕ) (x y : Cell L → Fin n) :
    youngOperator L n x y = ∑ a ∈ rowG L, ∑ b ∈ colG L,
      (((Equiv.Perm.sign b : ℤˣ) : ℤ) : ℂ) * (if x = y ∘ (a*b).symm then 1 else 0) := by
  simp only [youngOperator, Matrix.sum_apply, Matrix.smul_apply, cellPermutation, smul_eq_mul,
    rowG, colG]

/-! ### Horizontal strips -/

section Strip

variable {L M : YoungDiagram} (hsub : ∀ x, x ∈ M.cells → x ∈ L.cells)

def toL (c : Cell M) : Cell L := ⟨c.1, hsub _ c.2⟩

theorem toL_inj {a b : Cell M} (h : toL hsub a = toL hsub b) : a = b :=
  Subtype.ext (by have := congrArg Subtype.val h; exact this)

def eM : Cell M ≃ {c : Cell L // c.val ∈ M.cells} where
  toFun c := ⟨toL hsub c, c.2⟩
  invFun c := ⟨c.1.1, c.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

def extP (σ : Equiv.Perm (Cell M)) : Equiv.Perm (Cell L) := σ.extendDomain (eM hsub)

theorem extP_toL (σ : Equiv.Perm (Cell M)) (m : Cell M) :
    extP hsub σ (toL hsub m) = toL hsub (σ m) :=
  Equiv.Perm.extendDomain_apply_image σ (eM hsub) m

theorem extP_not (σ : Equiv.Perm (Cell M)) (c : Cell L) (hc : c.val ∉ M.cells) :
    extP hsub σ c = c :=
  Equiv.Perm.extendDomain_apply_not_subtype σ (eM hsub) hc

theorem extP_mul (σ τ : Equiv.Perm (Cell M)) : extP hsub (σ * τ) = extP hsub σ * extP hsub τ :=
  (Equiv.Perm.extendDomain_mul (eM hsub) σ τ).symm

theorem extP_sign (σ : Equiv.Perm (Cell M)) :
    Equiv.Perm.sign (extP hsub σ) = Equiv.Perm.sign σ :=
  Equiv.Perm.sign_extendDomain σ (eM hsub)

theorem extP_symm (σ : Equiv.Perm (Cell M)) : (extP hsub σ).symm = extP hsub σ.symm := rfl

theorem toL_mk (c : Cell L) (hc : c.val ∈ M.cells) : toL hsub ⟨c.val, hc⟩ = c := rfl

theorem extP_mem (σ : Equiv.Perm (Cell M)) (c : Cell L) :
    (extP hsub σ c).val ∈ M.cells ↔ c.val ∈ M.cells := by
  by_cases hc : c.val ∈ M.cells
  · rw [← toL_mk hsub c hc, extP_toL]
    exact ⟨fun _ => hc, fun _ => (σ _).2⟩
  · rw [extP_not hsub σ c hc]

theorem extP_inj {σ τ : Equiv.Perm (Cell M)} (h : extP hsub σ = extP hsub τ) : σ = τ := by
  ext1 m
  have := congrArg (fun p => p (toL hsub m)) h
  simp only [extP_toL] at this
  exact toL_inj hsub this

def resP (a : Equiv.Perm (Cell L)) (h : ∀ c : Cell L, (a c).val ∈ M.cells ↔ c.val ∈ M.cells) :
    Equiv.Perm (Cell M) where
  toFun m := ⟨(a (toL hsub m)).val, (h _).2 m.2⟩
  invFun m := ⟨(a.symm (toL hsub m)).val, by
    have := h (a.symm (toL hsub m)); simp only [Equiv.apply_symm_apply] at this
    exact this.1 m.2⟩
  left_inv m := by
    apply Subtype.ext
    show (a.symm (toL hsub _)).val = m.val
    rw [show toL hsub ⟨(a (toL hsub m)).val, (h _).2 m.2⟩ = a (toL hsub m) from rfl]
    simp [toL]
  right_inv m := by
    apply Subtype.ext
    show (a (toL hsub _)).val = m.val
    rw [show toL hsub ⟨(a.symm (toL hsub m)).val, _⟩ = a.symm (toL hsub m) from rfl]
    simp [toL]

theorem resP_spec (a : Equiv.Perm (Cell L)) (h : ∀ c : Cell L, (a c).val ∈ M.cells ↔ c.val ∈ M.cells)
    (m : Cell M) : toL hsub (resP hsub a h m) = a (toL hsub m) := rfl

/-- extension of a word on `M` by the new letter `d` on the strip. -/
def extW {d : ℕ} (u : Cell M → Fin d) : Cell L → Fin (d+1) :=
  fun c => if h : c.val ∈ M.cells then Fin.castSucc (u ⟨c.val, h⟩) else Fin.last d

theorem extW_toL {d : ℕ} (u : Cell M → Fin d) (m : Cell M) :
    extW (L := L) u (toL hsub m) = Fin.castSucc (u m) := by
  unfold extW; rw [dif_pos (show (toL hsub m).val ∈ M.cells from m.2)]; rfl

theorem extW_last_iff {d : ℕ} (u : Cell M → Fin d) (c : Cell L) :
    extW (L := L) u c = Fin.last d ↔ c.val ∉ M.cells := by
  unfold extW
  split_ifs with h
  · simp only [h, not_true_eq_false, iff_false]
    exact Fin.castSucc_ne_last _
  · simp [h]

include hsub in
theorem extW_inj {d : ℕ} {u v : Cell M → Fin d} (h : extW (L := L) u = extW v) : u = v := by
  funext m
  have := congrFun h (toL hsub m)
  rw [extW_toL, extW_toL] at this
  exact Fin.castSucc_injective _ this

theorem ext_comp {d : ℕ} (π : Equiv.Perm (Cell L)) (σ : Equiv.Perm (Cell M))
    (h : ∀ m, π (toL hsub m) = toL hsub (σ m)) (v : Cell M → Fin d) :
    extW v ∘ π.symm = extW (v ∘ σ.symm) := by
  funext c
  by_cases hc : c.val ∈ M.cells
  · rw [← toL_mk hsub c hc]
    have e : π.symm (toL hsub ⟨c.val, hc⟩) = toL hsub (σ.symm ⟨c.val, hc⟩) := by
      rw [Equiv.symm_apply_eq, h, Equiv.apply_symm_apply]
    simp only [Function.comp_apply, e, extW_toL]
  · have hc' : (π.symm c).val ∉ M.cells := by
      intro hm
      apply hc
      have := h ⟨(π.symm c).val, hm⟩
      rw [toL_mk, Equiv.apply_symm_apply] at this
      rw [this]; exact (σ _).2
    simp only [Function.comp_apply]
    rw [(extW_last_iff _ _).2 hc', (extW_last_iff _ _).2 hc]

variable (hbot : ∀ x ∈ L.cells, x ∉ M.cells → (x.1+1, x.2) ∉ L.cells)

include hbot in
theorem row_le (b : Equiv.Perm (Cell L)) (hb : ∀ c, (b c).val.2 = c.val.2) (c : Cell L)
    (hc : c.val ∉ M.cells) : (b c).val.1 ≤ c.val.1 := by
  by_contra hlt
  push Not at hlt
  apply hbot c.val c.2 hc
  have hbc := (b c).2
  rw [YoungDiagram.mem_cells] at hbc ⊢
  exact L.up_left_mem hlt (hb c).ge hbc

include hbot in
theorem key_fix (a b : Equiv.Perm (Cell L)) (ha : ∀ c, (a c).val.1 = c.val.1)
    (hb : ∀ c, (b c).val.2 = c.val.2)
    (hpat : ∀ c, ((a c).val ∈ M.cells ↔ (b.symm c).val ∈ M.cells))
    (c : Cell L) (hc : c.val ∉ M.cells) : b c = c := by
  have e1 : ∑ c : Cell L, (if (c.val ∉ M.cells) then (b c).val.1 else 0) =
      ∑ c : Cell L, (if (c.val ∉ M.cells) then c.val.1 else 0) := by
    have s1 := Equiv.sum_comp b (fun (c : Cell L) => if ((b.symm c).val ∉ M.cells) then c.val.1 else 0)
    simp only [Equiv.symm_apply_apply] at s1
    rw [s1]
    have s2 := Equiv.sum_comp a (fun (c : Cell L) => if (c.val ∉ M.cells) then c.val.1 else 0)
    simp only [ha] at s2
    rw [← s2]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [hpat c]
  have hle : ∀ c : Cell L, c ∈ Finset.univ →
      (if (c.val ∉ M.cells) then (b c).val.1 else 0) ≤
        (if (c.val ∉ M.cells) then c.val.1 else 0) := by
    intro c _
    by_cases h : c.val ∈ M.cells
    · simp [h]
    · simp only [h, not_false_eq_true, if_true]; exact row_le hbot b hb c h
  have := (Finset.sum_eq_sum_iff_of_le hle).1 e1 c (Finset.mem_univ _)
  simp only [hc, not_false_eq_true, if_true] at this
  exact Subtype.ext (Prod.ext this (hb c))

end Strip


section Strip2

variable {L M : YoungDiagram} (hsub : ∀ x, x ∈ M.cells → x ∈ L.cells)
  (hbot : ∀ x ∈ L.cells, x ∉ M.cells → (x.1+1, x.2) ∉ L.cells)

def stabG (M L : YoungDiagram) : Finset (Equiv.Perm (Cell L)) :=
  (rowG L).filter (fun κ => ∀ c : Cell L, c.val ∈ M.cells → κ c = c)

theorem pattern {d : ℕ} {u v : Cell M → Fin d} {a b : Equiv.Perm (Cell L)}
    (h : extW (L := L) u = extW v ∘ (a * b).symm) (c : Cell L) :
    (a c).val ∈ M.cells ↔ (b.symm c).val ∈ M.cells := by
  have e : extW (L := L) u (a c) = extW v (b.symm c) := by
    rw [h, Function.comp_apply]; congr 1; rw [Equiv.symm_apply_eq]; simp [Equiv.Perm.mul_apply]
  have h1 := extW_last_iff (L := L) u (a c)
  have h2 := extW_last_iff (L := L) v (b.symm c)
  rw [e] at h1
  exact not_iff_not.mp (h1.symm.trans h2)

theorem extP_pres (f : ℕ × ℕ → ℕ) (σ : Equiv.Perm (Cell M)) (h : ∀ m, f (σ m).val = f m.val)
    (c : Cell L) : f (extP hsub σ c).val = f c.val := by
  by_cases hc : c.val ∈ M.cells
  · rw [← toL_mk hsub c hc, extP_toL]; exact h _
  · rw [extP_not hsub σ c hc]

include hbot in
theorem stepA {d : ℕ} (u v : Cell M → Fin d) (a : Equiv.Perm (Cell L)) (ha : a ∈ rowG L) :
    ∑ b ∈ colG L, (((Equiv.Perm.sign b : ℤˣ) : ℤ) : ℂ) *
        (if extW (L := L) u = extW v ∘ (a*b).symm then 1 else 0) =
    ∑ β ∈ colG M, (((Equiv.Perm.sign β : ℤˣ) : ℤ) : ℂ) *
        (if extW (L := L) u = extW v ∘ (a * extP hsub β).symm then 1 else 0) := by
  symm
  refine Finset.sum_bij_ne_zero (fun β _ _ => extP hsub β) ?_ ?_ ?_ ?_
  · intro β hβ _
    simp only [colG, Finset.mem_filter, Finset.mem_univ, true_and] at hβ ⊢
    exact extP_pres hsub (fun x => x.2) β hβ
  · intro β₁ _ _ β₂ _ _ h; exact extP_inj hsub h
  · intro b hb hne
    have hx : extW (L := L) u = extW v ∘ (a*b).symm := by
      by_contra hx; simp [hx] at hne
    have ha' : ∀ c, (a c).val.1 = c.val.1 := by simpa [rowG] using ha
    have hb' : ∀ c, (b c).val.2 = c.val.2 := by simpa [colG] using hb
    have hfix := key_fix hbot a b ha' hb' (pattern hx)
    have hpres : ∀ c : Cell L, (b c).val ∈ M.cells ↔ c.val ∈ M.cells := by
      intro c
      by_cases hc : c.val ∈ M.cells
      · simp only [hc, iff_true]
        by_contra hbc
        have h1 := b.injective (hfix (b c) hbc)
        rw [h1] at hbc; exact hbc hc
      · rw [hfix c hc]
    have hext : extP hsub (resP hsub b hpres) = b := by
      ext1 c
      by_cases hc : c.val ∈ M.cells
      · rw [← toL_mk hsub c hc, extP_toL, resP_spec]
      · rw [extP_not hsub _ c hc, hfix c hc]
    refine ⟨resP hsub b hpres, ?_, ?_, hext⟩
    · simp only [colG, Finset.mem_filter, Finset.mem_univ, true_and]
      intro m
      show (b (toL hsub m)).val.2 = m.val.2
      exact hb' _
    · rw [← extP_sign hsub, hext]; exact hne
  · intro β _ _; rw [extP_sign]

theorem valB {d : ℕ} (u v : Cell M → Fin d) (σ κ : Equiv.Perm (Cell L))
    (σ' : Equiv.Perm (Cell M)) (hσ : ∀ m, σ (toL hsub m) = toL hsub (σ' m))
    (hκ : ∀ c : Cell L, c.val ∈ M.cells → κ c = c) :
    ∑ β ∈ colG M, (((Equiv.Perm.sign β : ℤˣ) : ℤ) : ℂ) *
        (if u = v ∘ (σ' * β).symm then 1 else 0) =
    ∑ β ∈ colG M, (((Equiv.Perm.sign β : ℤˣ) : ℤ) : ℂ) *
        (if extW (L := L) u = extW v ∘ (σ * κ * extP hsub β).symm then 1 else 0) := by
  refine Finset.sum_congr rfl fun β _ => ?_
  have hc : ∀ m, (σ * κ * extP hsub β) (toL hsub m) = toL hsub ((σ' * β) m) := by
    intro m
    simp only [Equiv.Perm.mul_apply, extP_toL]
    rw [hκ _ (β m).2, hσ]
  rw [ext_comp hsub _ (σ' * β) hc v]
  congr 2
  exact propext ⟨fun h => h ▸ rfl, fun h => extW_inj hsub h⟩

include hbot in
theorem stepB {d : ℕ} (u v : Cell M → Fin d) :
    ∑ a ∈ rowG L, ∑ β ∈ colG M, (((Equiv.Perm.sign β : ℤˣ) : ℤ) : ℂ) *
        (if extW (L := L) u = extW v ∘ (a * extP hsub β).symm then 1 else 0) =
    ∑ x ∈ rowG M ×ˢ stabG M L, ∑ β ∈ colG M, (((Equiv.Perm.sign β : ℤˣ) : ℤ) : ℂ) *
        (if u = v ∘ (x.1 * β).symm then 1 else 0) := by
  symm
  refine Finset.sum_bij_ne_zero (fun x _ _ => extP hsub x.1 * x.2) ?_ ?_ ?_ ?_
  · intro x hx _
    obtain ⟨h1, h2⟩ := Finset.mem_product.1 hx
    simp only [rowG, stabG, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2 ⊢
    intro c
    rw [Equiv.Perm.mul_apply, extP_pres hsub (fun x => x.1) x.1 h1, h2.1]
  · intro x₁ hx₁ _ x₂ hx₂ _ h
    have k1 := (Finset.mem_filter.1 (Finset.mem_product.1 hx₁).2).2
    have k2 := (Finset.mem_filter.1 (Finset.mem_product.1 hx₂).2).2
    have e1 : x₁.1 = x₂.1 := by
      ext1 m
      have := congrArg (fun p => p (toL hsub m)) h
      simp only [Equiv.Perm.mul_apply] at this
      rw [k1 _ m.2, k2 _ m.2] at this
      rw [extP_toL, extP_toL] at this
      exact toL_inj hsub this
    have e2 : x₁.2 = x₂.2 := by
      rw [e1] at h; exact mul_left_cancel h
    exact Prod.ext e1 e2
  · intro a ha hne
    obtain ⟨β, hβ, hne'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hx : extW (L := L) u = extW v ∘ (a * extP hsub β).symm := by
      by_contra hx; simp [hx] at hne'
    have hpres : ∀ c : Cell L, (a c).val ∈ M.cells ↔ c.val ∈ M.cells := by
      intro c
      rw [pattern hx c, extP_symm, extP_mem]
    have ha' : ∀ c, (a c).val.1 = c.val.1 := by simpa [rowG] using ha
    set σ := resP hsub a hpres with hσdef
    have hmul : extP hsub σ * ((extP hsub σ)⁻¹ * a) = a := mul_inv_cancel_left _ _
    have hκ : ∀ c : Cell L, c.val ∈ M.cells → ((extP hsub σ)⁻¹ * a) c = c := by
      intro c hc
      rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq, ← toL_mk hsub c hc, extP_toL,
        resP_spec]
    have hσmem : σ ∈ rowG M := by
      simp only [rowG, Finset.mem_filter, Finset.mem_univ, true_and]
      intro m
      show (a (toL hsub m)).val.1 = m.val.1
      exact ha' _
    have hκmem : (extP hsub σ)⁻¹ * a ∈ stabG M L := by
      simp only [rowG, stabG, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun c => ?_, hκ⟩
      have := extP_pres hsub (fun x => x.1) σ (fun m => ha' (toL hsub m))
        (((extP hsub σ)⁻¹ * a) c)
      rw [← this, ← Equiv.Perm.mul_apply, hmul, ha']
    refine ⟨(σ, (extP hsub σ)⁻¹ * a), Finset.mem_product.2 ⟨hσmem, hκmem⟩, ?_, hmul⟩
    rw [valB hsub u v (extP hsub σ) _ σ (fun m => extP_toL hsub σ m) hκ, hmul]
    exact hne
  · intro x hx _
    have k1 := (Finset.mem_filter.1 (Finset.mem_product.1 hx).2).2
    exact valB hsub u v (extP hsub x.1) x.2 x.1 (fun m => extP_toL hsub x.1 m) k1

include hsub hbot in
theorem young_restrict {d : ℕ} (u v : Cell M → Fin d) :
    youngOperator L (d+1) (extW u) (extW v) = ((stabG M L).card : ℂ) * youngOperator M d u v := by
  rw [young_apply, young_apply, Finset.sum_congr rfl (fun a ha => stepA hsub hbot u v a ha),
    stepB hsub hbot u v, Finset.sum_product, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← nsmul_eq_mul, ← Finset.sum_const]

theorem stabG_card_pos : 0 < (stabG M L).card :=
  Finset.card_pos.2 ⟨1, by simp [stabG, rowG]⟩

/-- the embedding matrix of words -/
def iota (M L : YoungDiagram) (d : ℕ) : Matrix (Cell L → Fin (d+1)) (Cell M → Fin d) ℂ :=
  fun x u => if x = extW u then 1 else 0

theorem iota_sandwich {d : ℕ} (Y : Op (Cell L → Fin (d+1))) (u v : Cell M → Fin d) :
    ((iota M L d)ᴴ * Y * iota M L d) u v = Y (extW u) (extW v) := by
  simp [Matrix.mul_apply, iota, Matrix.conjTranspose_apply]

include hsub hbot in
theorem iota_young (d : ℕ) :
    (iota M L d)ᴴ * youngOperator L (d+1) * iota M L d =
      ((stabG M L).card : ℂ) • youngOperator M d := by
  ext u v
  rw [iota_sandwich, young_restrict hsub hbot, Matrix.smul_apply, smul_eq_mul]

/-! ### embedMatrix -/

theorem emb_cc {d : ℕ} (A : Op (Fin d)) (i j : Fin d) :
    embedMatrix d A i.castSucc j.castSucc = A i j := by
  simp [embedMatrix]

theorem emb_ll {d : ℕ} (A : Op (Fin d)) : embedMatrix d A (Fin.last d) (Fin.last d) = 1 := by
  simp [embedMatrix]

theorem emb_cl {d : ℕ} (A : Op (Fin d)) (i : Fin d) :
    embedMatrix d A i.castSucc (Fin.last d) = 0 := by
  simp [embedMatrix]

theorem emb_lc {d : ℕ} (A : Op (Fin d)) (j : Fin d) :
    embedMatrix d A (Fin.last d) j.castSucc = 0 := by
  simp [embedMatrix, Nat.ne_of_lt j.isLt]

theorem emb_conjTranspose {d : ℕ} (A : Op (Fin d)) :
    embedMatrix d Aᴴ = (embedMatrix d A)ᴴ := by
  ext i j
  rcases Fin.eq_castSucc_or_eq_last i with ⟨i, rfl⟩ | rfl <;>
  rcases Fin.eq_castSucc_or_eq_last j with ⟨j, rfl⟩ | rfl <;>
  simp [Matrix.conjTranspose_apply, emb_cc, emb_ll, emb_cl, emb_lc]

include hsub in
theorem tensor_iota {d : ℕ} (A : Op (Fin d)) :
    cellTensor L (embedMatrix d A) * iota M L d = iota M L d * cellTensor M A := by
  ext x w
  simp only [Matrix.mul_apply, iota, cellTensor, mul_ite, mul_one, mul_zero, ite_mul, one_mul,
    zero_mul]
  rw [Finset.sum_ite_eq' Finset.univ (extW w), if_pos (Finset.mem_univ _)]
  by_cases hx : ∃ v : Cell M → Fin d, x = extW (L := L) v
  · obtain ⟨v, rfl⟩ := hx
    rw [Finset.sum_eq_single v (fun v' _ hv' => if_neg (fun h => hv' (extW_inj hsub h).symm))
      (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
    rw [← Fintype.prod_subtype_mul_prod_subtype (fun c : Cell L => c.val ∈ M.cells)]
    rw [Finset.prod_eq_one (s := Finset.univ) (f := fun (c : {c : Cell L // ¬ c.val ∈ M.cells}) =>
      embedMatrix d A (extW v c.1) (extW w c.1)) (fun c _ => by
        rw [(extW_last_iff _ _).2 c.2, (extW_last_iff _ _).2 c.2, emb_ll]), mul_one]
    rw [← Equiv.prod_comp (eM hsub)]
    refine Finset.prod_congr rfl fun m _ => ?_
    show embedMatrix d A (extW v (toL hsub m)) (extW w (toL hsub m)) = _
    rw [extW_toL, extW_toL, emb_cc]
  · rw [Finset.sum_eq_zero (fun v _ => if_neg (fun h => hx ⟨v, h⟩))]
    by_contra hne
    rw [← ne_eq, Finset.prod_ne_zero_iff] at hne
    have hM : ∀ m : Cell M, x (toL hsub m) ≠ Fin.last d := by
      intro m h
      have := hne (toL hsub m) (Finset.mem_univ _)
      rw [h, extW_toL, emb_lc] at this
      exact this rfl
    apply hx
    refine ⟨fun m => (x (toL hsub m)).castPred (hM m), ?_⟩
    funext c
    by_cases hc : c.val ∈ M.cells
    · rw [← toL_mk hsub c hc, extW_toL, Fin.castSucc_castPred]
    · rw [(extW_last_iff _ _).2 hc]
      have := hne c (Finset.mem_univ _)
      rw [(extW_last_iff _ _).2 hc] at this
      rcases Fin.eq_castSucc_or_eq_last (x c) with ⟨i, hi⟩ | hi
      · rw [hi, emb_cl] at this; exact absurd rfl this
      · exact hi

end Strip2



theorem branches_sub {d : ℕ} {L M : YoungDiagram} (hM : M ∈ branches d L) :
    ∀ x, x ∈ M.cells → x ∈ L.cells := by
  have h := (Finset.mem_filter.1 hM).2
  rintro ⟨i, j⟩ hx
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen] at hx ⊢
  exact lt_of_lt_of_le hx (h i).2

theorem branches_bot {d : ℕ} {L M : YoungDiagram} (hM : M ∈ branches d L) :
    ∀ x ∈ L.cells, x ∉ M.cells → (x.1+1, x.2) ∉ L.cells := by
  have h := (Finset.mem_filter.1 hM).2
  rintro ⟨i, j⟩ _ hxM hx1
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen] at hxM hx1
  exact hxM (lt_of_lt_of_le hx1 (h i).1)

theorem col_mem_young (L : YoungDiagram) {n : ℕ} {o : Type} [Fintype o]
    (N : Matrix (Cell L → Fin n) o ℂ) (j : o) :
    toLp 2 (fun k => (youngOperator L n * N) k j) ∈ schurModule L n := by
  refine ⟨toLp 2 (fun k => N k j), ?_⟩
  ext k
  simp [Matrix.toLpLin_apply, Matrix.mulVec, Matrix.mul_apply, dotProduct]

theorem youngH_mul_tensor (L : YoungDiagram) {d : ℕ} (A : Op (Fin d)) :
    (youngOperator L d)ᴴ * cellTensor L A = cellTensor L A * (youngOperator L d)ᴴ := by
  have h := young_mul_ctR L Aᴴ
  have h2 := congrArg Matrix.conjTranspose h
  simp only [Matrix.conjTranspose_mul, ctR_conjTranspose, Matrix.conjTranspose_conjTranspose] at h2
  rw [cellTensor_eq]
  exact h2.symm

theorem young_eq_zero_of_empty (L : YoungDiagram) (n : ℕ) (h : youngOperator L n = 0) :
    IsEmpty (SchurIndex L n) := by
  have : schurModule L n = ⊥ := by
    rw [schurModule, h, map_zero, LinearMap.range_zero]
  have h0 : Module.finrank ℂ (schurModule L n) = 0 := by rw [this, finrank_bot]
  rw [SchurIndex, h0]
  infer_instance

theorem aaa_zero {m : Type} [Fintype m] {Y : Matrix m m ℂ} (h : Y * Yᴴ * Y = 0) : Y = 0 := by
  have h1 : (Yᴴ * Y)ᴴ * (Yᴴ * Y) = 0 := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc _ = Yᴴ * (Y * Yᴴ * Y) := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h, Matrix.mul_zero]
  rw [Matrix.conjTranspose_mul_self_eq_zero, Matrix.conjTranspose_mul_self_eq_zero] at h1
  exact h1

/-- The explicit branching embedding (before normalization). -/
def Fmat (d : ℕ) (L M : YoungDiagram) : Matrix (SchurIndex L (d+1)) (SchurIndex M d) ℂ :=
  (Bm (schurBasis L (d+1)))ᴴ *
    (youngOperator L (d+1) * iota M L d * (youngOperator M d)ᴴ) * Bm (schurBasis M d)

section
variable {d : ℕ} {L M : YoungDiagram} (hM : M ∈ branches d L)

include hM in
theorem K_tensor (A : Op (Fin d)) :
    youngOperator L (d+1) * iota M L d * (youngOperator M d)ᴴ * cellTensor M A =
      cellTensor L (embedMatrix d A) *
        (youngOperator L (d+1) * iota M L d * (youngOperator M d)ᴴ) := by
  have h1 := youngH_mul_tensor M A
  have h2 := tensor_iota (branches_sub hM) A
  have h3 := young_mul_ctR L (embedMatrix d A)
  rw [← cellTensor_eq] at h3
  calc _ = youngOperator L (d+1) * (iota M L d * cellTensor M A) * (youngOperator M d)ᴴ := by
        rw [Matrix.mul_assoc, h1]; simp only [Matrix.mul_assoc]
    _ = youngOperator L (d+1) * cellTensor L (embedMatrix d A) * iota M L d *
          (youngOperator M d)ᴴ := by rw [← h2]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [h3]; simp only [Matrix.mul_assoc]

theorem projK :
    Bm (schurBasis L (d+1)) * ((Bm (schurBasis L (d+1)))ᴴ *
      (youngOperator L (d+1) * iota M L d * (youngOperator M d)ᴴ)) =
      youngOperator L (d+1) * iota M L d * (youngOperator M d)ᴴ := by
  apply proj_col
  intro j
  have := col_mem_young L (iota M L d * (youngOperator M d)ᴴ) j
  simpa only [Matrix.mul_assoc] using this

section Generic
variable {a b i j : Type} [Fintype a] [Fintype b] [Fintype i] [Fintype j]

theorem gen_intertwine (BL : Matrix a i ℂ) (BM : Matrix b j ℂ) (K : Matrix a b ℂ)
    (TL : Matrix a a ℂ) (TM : Matrix b b ℂ) (hK : BL * (BLᴴ * K) = K)
    (hKT : K * TM = TL * K) (hT : BM * (BMᴴ * (TM * BM)) = TM * BM) :
    BLᴴ * TL * BL * (BLᴴ * K * BM) = BLᴴ * K * BM * (BMᴴ * TM * BM) := by
  calc _ = BLᴴ * (TL * (BL * (BLᴴ * K))) * BM := by simp only [Matrix.mul_assoc]
    _ = BLᴴ * K * (BM * (BMᴴ * (TM * BM))) := by
        rw [hK, ← hKT, hT]; simp only [Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]

theorem gen_zero (BL : Matrix a i ℂ) (BM : Matrix b j ℂ) (K : Matrix a b ℂ) (Y : Matrix b b ℂ)
    (hK : BL * (BLᴴ * K) = K) (hY : BM * (BMᴴ * Y) = Y) (h0 : BLᴴ * K * BM = 0) : K * Y = 0 := by
  calc K * Y = (BL * (BLᴴ * K)) * (BM * (BMᴴ * Y)) := by rw [hK, hY]
    _ = BL * (BLᴴ * K * BM) * (BMᴴ * Y) := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [h0, Matrix.mul_zero, Matrix.zero_mul]

end Generic

include hM in
theorem F_intertwine (A : Op (Fin d)) :
    q L (schurBasis L (d+1)) (embedMatrix d A) * Fmat d L M =
      Fmat d L M * q M (schurBasis M d) A := by
  rw [q_eq, q_eq, Fmat]
  have hT := proj_ctR M A (schurBasis M d) (schurBasis M d)
  rw [← cellTensor_eq] at hT
  exact gen_intertwine _ _ _ _ _ projK (K_tensor hM A) hT

include hM in
theorem F_ne_zero (hN : Nonempty (SchurIndex M d)) : Fmat d L M ≠ 0 := by
  intro hF
  have hY : Bm (schurBasis M d) * ((Bm (schurBasis M d))ᴴ * youngOperator M d) =
      youngOperator M d := by
    apply proj_col
    intro j
    have := col_mem_young M (1 : Matrix (Cell M → Fin d) (Cell M → Fin d) ℂ) j
    simpa only [Matrix.mul_one] using this
  have h2 := gen_zero _ _ _ _ projK hY hF
  have h3 : (iota M L d)ᴴ * (youngOperator L (d+1) * iota M L d * (youngOperator M d)ᴴ *
      youngOperator M d) = ((stabG M L).card : ℂ) •
        (youngOperator M d * (youngOperator M d)ᴴ * youngOperator M d) := by
    have := iota_young (branches_sub hM) (branches_bot hM) d
    calc _ = ((iota M L d)ᴴ * youngOperator L (d+1) * iota M L d) * (youngOperator M d)ᴴ *
          youngOperator M d := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [this]; simp only [Matrix.smul_mul]
  rw [h2, Matrix.mul_zero] at h3
  have hc : ((stabG M L).card : ℂ) ≠ 0 := by
    exact_mod_cast (stabG_card_pos (M := M) (L := L)).ne'
  have h4 := (smul_eq_zero.1 h3.symm).resolve_left hc
  have := young_eq_zero_of_empty M d (aaa_zero h4)
  obtain ⟨j⟩ := hN
  exact isEmptyElim j

end

theorem exists_branch (d : ℕ) (L : YoungDiagram) (M : {M : YoungDiagram // M ∈ branches d L}) :
    ∃ G : Matrix (SchurIndex L (d+1)) (SchurIndex M.val d) ℂ, Gᴴ * G = 1 ∧
      ∀ A : Op (Fin d), q L (schurBasis L (d+1)) (embedMatrix d A) * G =
        G * q M.val (schurBasis M.val d) A := by
  obtain ⟨M, hM⟩ := M
  rcases isEmpty_or_nonempty (SchurIndex M d) with hE | hN
  · refine ⟨0, ?_, fun A => ?_⟩
    · ext i; exact isEmptyElim i
    · ext i j; exact isEmptyElim j
  set F := Fmat d L M
  have hint := F_intertwine hM
  have hadj : ∀ A : Op (Fin d), Fᴴ * q L (schurBasis L (d+1)) (embedMatrix d A) =
      q M (schurBasis M d) A * Fᴴ := by
    intro A
    have h := congrArg Matrix.conjTranspose (hint Aᴴ)
    simp only [Matrix.conjTranspose_mul, ← q_adj, emb_conjTranspose,
      Matrix.conjTranspose_conjTranspose] at h
    exact h
  obtain ⟨z, hz⟩ := q_schur_lemma M d (schurBasis M d) (Fᴴ * F) (fun V => by
    rw [← Matrix.mul_assoc, ← hadj, Matrix.mul_assoc, hint, Matrix.mul_assoc])
  obtain ⟨j⟩ := hN
  have hzj : (Fᴴ * F) j j = z := by rw [hz]; simp
  have hnn : 0 ≤ z := hzj ▸ (Matrix.posSemidef_conjTranspose_mul_self F).diag_nonneg
  have hz0 : z ≠ 0 := by
    intro h0
    rw [h0, zero_smul, Matrix.conjTranspose_mul_self_eq_zero] at hz
    exact F_ne_zero hM ⟨j⟩ hz
  have hre : z = ((z.re : ℝ) : ℂ) := by
    apply Complex.ext
    · simp
    · simp only [Complex.ofReal_im]; exact (Complex.nonneg_iff.1 hnn).2.symm
  have hpos : 0 < z.re := by
    rcases (Complex.nonneg_iff.1 hnn).1.lt_or_eq with h | h
    · exact h
    · exact absurd (by rw [hre, ← h]; simp) hz0
  set s : ℝ := (Real.sqrt z.re)⁻¹
  refine ⟨(s : ℂ) • F, ?_, fun A => ?_⟩
  · rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hz, smul_smul]
    have hr : s * s * z.re = 1 := by
      simp only [s]; rw [← mul_inv, Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
    have : star (s : ℂ) * (s : ℂ) * z = 1 := by
      rw [hre, Complex.star_def, Complex.conj_ofReal]; exact_mod_cast hr
    rw [this, one_smul]
  · rw [Matrix.mul_smul, hint, Matrix.smul_mul]


theorem adj_rel {d : ℕ} {L M : YoungDiagram}
    (G : Matrix (SchurIndex L (d+1)) (SchurIndex M d) ℂ)
    (hG : ∀ V : Matrix.unitaryGroup (Fin d) ℂ,
      G * q M (schurBasis M d) (V : Op (Fin d)) =
        q L (schurBasis L (d+1)) (embedMatrix d (V : Op (Fin d))) * G)
    (V : Matrix.unitaryGroup (Fin d) ℂ) :
    Gᴴ * q L (schurBasis L (d+1)) (embedMatrix d (V : Op (Fin d))) =
      q M (schurBasis M d) (V : Op (Fin d)) * Gᴴ := by
  have h := congrArg Matrix.conjTranspose (hG (star V))
  rw [Unitary.coe_star, Matrix.star_eq_conjTranspose] at h
  simp only [Matrix.conjTranspose_mul, ← q_adj, emb_conjTranspose,
    Matrix.conjTranspose_conjTranspose] at h
  exact h.symm

theorem cross_rel {d : ℕ} {L M N : YoungDiagram}
    (G1 : Matrix (SchurIndex L (d+1)) (SchurIndex M d) ℂ)
    (G2 : Matrix (SchurIndex L (d+1)) (SchurIndex N d) ℂ)
    (h1 : ∀ V : Matrix.unitaryGroup (Fin d) ℂ,
      G1 * q M (schurBasis M d) (V : Op (Fin d)) =
        q L (schurBasis L (d+1)) (embedMatrix d (V : Op (Fin d))) * G1)
    (h2 : ∀ V : Matrix.unitaryGroup (Fin d) ℂ,
      G2 * q N (schurBasis N d) (V : Op (Fin d)) =
        q L (schurBasis L (d+1)) (embedMatrix d (V : Op (Fin d))) * G2)
    (V : Matrix.unitaryGroup (Fin d) ℂ) :
    q M (schurBasis M d) (V : Op (Fin d)) * (G1ᴴ * G2) =
      (G1ᴴ * G2) * q N (schurBasis N d) (V : Op (Fin d)) := by
  rw [← Matrix.mul_assoc, ← adj_rel G1 h1, Matrix.mul_assoc, ← h2, Matrix.mul_assoc]

theorem bf_orth (d : ℕ) (L : YoungDiagram) (E : BranchFamily d L) (hE : IsBranchFamily d L E)
    (M N : {M : YoungDiagram // M ∈ branches d L}) (hMN : M ≠ N) : (E M)ᴴ * E N = 0 :=
  q_inequivalent M.val N.val d (fun h => hMN (Subtype.ext h)) _ _ _
    (cross_rel (E M) (E N) (hE M).2 (hE N).2)

theorem bf_complete (d : ℕ) (L : YoungDiagram) (E : BranchFamily d L)
    (hE : IsBranchFamily d L E) :
    ∑ M, E M * (E M)ᴴ = 1 := by
  set P := ∑ M, E M * (E M)ᴴ with hPdef
  have hPP : P * P = P := by
    rw [hPdef, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun M _ => ?_
    rw [Finset.sum_eq_single M]
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (E M)ᴴ, (hE M).1, Matrix.one_mul]
    · intro N _ hNM
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (E M)ᴴ, bf_orth d L E hE M N (Ne.symm hNM),
        Matrix.zero_mul, Matrix.mul_zero]
    · intro h; exact absurd (Finset.mem_univ M) h
  have hPH : Pᴴ = P := by
    rw [hPdef, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun M _ => ?_
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have htr : P.trace = (1 : Op (SchurIndex L (d+1))).trace := by
    rw [hPdef, Matrix.trace_sum, Matrix.trace_one]
    have : ∀ M : {M : YoungDiagram // M ∈ branches d L}, (E M * (E M)ᴴ).trace =
        (schurCount M.val d : ℂ) := by
      intro M
      rw [Matrix.trace_mul_comm, (hE M).1, Matrix.trace_one, Fintype.card_fin,
        schurModule_finrank]
    rw [Finset.sum_congr rfl fun M _ => this M, Fintype.card_fin, schurModule_finrank,
      ssyt_branching, Nat.cast_sum]
    exact (Finset.sum_subtype (branches d L) (fun _ => Iff.rfl)
      (fun M => (schurCount M d : ℂ))).symm
  have hQ : (1 - P)ᴴ * (1 - P) = 1 - P := by
    rw [Matrix.conjTranspose_sub, hPH, Matrix.conjTranspose_one, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_sub, hPP, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul]
    abel
  have h0 : ((1 - P)ᴴ * (1 - P)).trace = 0 := by
    rw [hQ, Matrix.trace_sub, htr, sub_self]
  rw [Matrix.trace_conjTranspose_mul_self_eq_zero_iff, sub_eq_zero] at h0
  exact h0.symm

theorem bfp (d : ℕ) (L : YoungDiagram) (hL : height L ≤ d+1)
    (E : BranchFamily d L) (hE : IsBranchFamily d L E) :
    (∀ (M : {M : YoungDiagram // M ∈ branches d L}) (A : Op (Fin d)),
      q L (schurBasis L (d+1)) (embedMatrix d A) * E M = E M * q M.val (schurBasis M.val d) A) ∧
    (∀ M N : {M : YoungDiagram // M ∈ branches d L}, M ≠ N → (E M)ᴴ * E N = 0) ∧
    (∑ M, E M * (E M)ᴴ = 1) := by
  refine ⟨fun M A => ?_, bf_orth d L E hE, bf_complete d L E hE⟩
  choose G hG using exists_branch d L
  have hGb : IsBranchFamily d L G := fun N => ⟨(hG N).1, fun V => ((hG N).2 V).symm⟩
  have hGc := bf_complete d L G hGb
  have hsum' : ∀ X : Matrix (SchurIndex L (d+1)) (SchurIndex M.val d) ℂ,
      X = ∑ N, G N * ((G N)ᴴ * X) := by
    intro X
    calc X = (∑ N, G N * (G N)ᴴ) * X := by rw [hGc, Matrix.one_mul]
      _ = _ := by rw [Matrix.sum_mul]; simp only [Matrix.mul_assoc]
  have hsum := hsum' (E M)
  obtain ⟨z, hz⟩ := q_schur_lemma M.val d _ ((G M)ᴴ * E M)
    (fun V => cross_rel (G M) (E M) (hGb M).2 (hE M).2 V)
  have hEM : E M = z • G M := by
    rw [hsum, Finset.sum_eq_single M]
    · rw [hz, Matrix.mul_smul, Matrix.mul_one]
    · intro N _ hNM
      rw [q_inequivalent N.val M.val d (fun h => hNM (Subtype.ext h)) _ _ _
        (cross_rel (G N) (E M) (hGb N).2 (hE M).2), Matrix.mul_zero]
    · intro h; exact absurd (Finset.mem_univ M) h
  rw [hEM, Matrix.mul_smul, (hG M).2 A, Matrix.smul_mul]

end BR

end MixedCloning.Optimal

open MixedCloning.Optimal in
theorem solution (d : ℕ) (L : YoungDiagram) (hL : height L ≤ d+1)
    (E : BranchFamily d L) (hE : IsBranchFamily d L E) :
    (∀ (M : {M : YoungDiagram // M ∈ branches d L}) (A : Op (Fin d)),
      q L (schurBasis L (d+1)) (embedMatrix d A) * E M = E M * q M.val (schurBasis M.val d) A) ∧
    (∀ M N : {M : YoungDiagram // M ∈ branches d L}, M ≠ N → (E M)ᴴ * E N = 0) ∧
    (∑ M, E M * (E M)ᴴ = 1) :=
  BR.bfp d L hL E hE
