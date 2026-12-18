-- Prove2me | solution 1 for RenyiGapFreeGirth.theorem_2_1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T08:19:27.888954+00:00
-- url     : https://prove2.me/submissions/5606bbad-4389-4edc-bfd0-c12f7d7aa549
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_45.hex_a3.Def_RenyiGapFreeGirth_Quantum
import Definitions.hex_a7.hex_be.Def_RenyiGapFreeGirth_Filter
import Theorems.hex_3f.hex_6b.Thm_RenyiGapFreeGirth_theorem_4_7
import Theorems.hex_ec.hex_d4.Thm_RenyiGapFreeGirth_proposition_5_1
import Theorems.hex_26.hex_11.Thm_RenyiGapFreeGirth_proposition_5_4
import Theorems.hex_36.hex_52.Thm_RenyiGapFreeGirth_proposition_6_3
import Theorems.hex_7c.hex_b5.Thm_RenyiGapFreeGirth_proposition_6_4

section sec_Glue

open Matrix
open scoped ComplexOrder

namespace G21

open RenyiGapFreeGirth

section perm

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- being a permutation matrix -/
def IsPermMat (P : Matrix V V ℝ) : Prop := ∃ σ : Equiv.Perm V, P = σ.permMatrix ℝ

lemma permMatrix_apply' (σ : Equiv.Perm V) (i j : V) :
    σ.permMatrix ℝ i j = if σ i = j then 1 else 0 := by
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]

lemma IsPermMat.one : IsPermMat (1 : Matrix V V ℝ) := ⟨1, by simp⟩

lemma IsPermMat.mul {P Q : Matrix V V ℝ} (hP : IsPermMat P) (hQ : IsPermMat Q) :
    IsPermMat (P * Q) := by
  obtain ⟨σ, rfl⟩ := hP
  obtain ⟨τ, rfl⟩ := hQ
  exact ⟨τ * σ, by rw [Matrix.permMatrix_mul]⟩

lemma permMatrix_inv_mul (σ : Equiv.Perm V) :
    (σ⁻¹).permMatrix ℝ * σ.permMatrix ℝ = 1 := by
  rw [← Matrix.permMatrix_mul]; simp

lemma IsPermMat.inv_eq {P : Matrix V V ℝ} {σ : Equiv.Perm V} (h : P = σ.permMatrix ℝ) :
    P⁻¹ = (σ⁻¹).permMatrix ℝ := by
  rw [h]
  exact Matrix.inv_eq_left_inv (permMatrix_inv_mul σ)

lemma IsPermMat.inv {P : Matrix V V ℝ} (hP : IsPermMat P) : IsPermMat P⁻¹ := by
  obtain ⟨σ, h⟩ := hP
  exact ⟨σ⁻¹, IsPermMat.inv_eq h⟩

lemma IsPermMat.mul_inv {P : Matrix V V ℝ} (hP : IsPermMat P) : P * P⁻¹ = 1 := by
  obtain ⟨σ, h⟩ := hP
  rw [IsPermMat.inv_eq h, h, ← Matrix.permMatrix_mul]; simp

lemma IsPermMat.inv_mul {P : Matrix V V ℝ} (hP : IsPermMat P) : P⁻¹ * P = 1 := by
  obtain ⟨σ, h⟩ := hP
  rw [IsPermMat.inv_eq h, h, permMatrix_inv_mul]

lemma IsPermMat.orth {P : Matrix V V ℝ} (hP : IsPermMat P) :
    P ∈ Matrix.orthogonalGroup V ℝ := by
  obtain ⟨σ, rfl⟩ := hP
  rw [Matrix.mem_orthogonalGroup_iff', Matrix.transpose_permMatrix, permMatrix_inv_mul]

lemma IsPermMat.list_prod (L : List (Matrix V V ℝ)) (hL : ∀ P ∈ L, IsPermMat P) :
    IsPermMat L.prod := by
  induction L with
  | nil => simpa using IsPermMat.one
  | cons P L ih =>
    rw [List.prod_cons]
    exact (hL P (List.mem_cons_self)).mul (ih fun Q hQ => hL Q (List.mem_cons_of_mem _ hQ))

end perm

section word

variable {ι V : Type*} [DecidableEq ι] [Fintype V] [DecidableEq V]

/-- the unit of a permutation matrix -/
noncomputable def unitOf (P : Matrix V V ℝ) (hP : IsPermMat P) : (Matrix V V ℝ)ˣ :=
  ⟨P, P⁻¹, hP.mul_inv, hP.inv_mul⟩

lemma wordEval_eq_lift (P : ι → Matrix V V ℝ) (hP : ∀ i, IsPermMat (P i)) (w : FreeGroup ι) :
    wordEval P w = ((FreeGroup.lift fun i => unitOf (P i) (hP i)) w : Matrix V V ℝ) := by
  conv_rhs => rw [← FreeGroup.mk_toWord (x := w)]
  rw [FreeGroup.lift_mk]
  unfold wordEval
  rw [← Units.coeHom_apply, map_list_prod, List.map_map]
  congr 1
  refine List.map_congr_left fun a _ => ?_
  rcases a with ⟨i, b⟩
  cases b <;> simp [unitOf, Matrix.coe_units_inv]

lemma wordEval_mul (P : ι → Matrix V V ℝ) (hP : ∀ i, IsPermMat (P i)) (w w' : FreeGroup ι) :
    wordEval P (w * w') = wordEval P w * wordEval P w' := by
  rw [wordEval_eq_lift P hP, wordEval_eq_lift P hP, wordEval_eq_lift P hP, map_mul, Units.val_mul]

lemma wordEval_one (P : ι → Matrix V V ℝ) : wordEval P (1 : FreeGroup ι) = 1 := by
  simp [wordEval, FreeGroup.toWord_one]

lemma wordEval_isPerm (P : ι → Matrix V V ℝ) (hP : ∀ i, IsPermMat (P i)) (w : FreeGroup ι) :
    IsPermMat (wordEval P w) := by
  unfold wordEval
  apply IsPermMat.list_prod
  intro Q hQ
  rw [List.mem_map] at hQ
  obtain ⟨⟨i, b⟩, _, rfl⟩ := hQ
  cases b
  · exact (hP i).inv
  · exact hP i

end word

section leg

variable {k γ r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

lemma legRep_one (U : Fin k → Matrix V V ℝ) : legRep (γ := γ) (r := r) U 1 = 1 := by
  ext a b
  simp only [legRep, Pi.one_apply, wordEval_one, Matrix.one_apply]
  rw [Finset.prod_boole]
  simp only [Finset.mem_univ, true_implies]
  congr 1
  exact propext ⟨fun h => funext h, fun h l => congrFun h l⟩

lemma legRep_mul (U : Fin k → Matrix V V ℝ) (hU : ∀ j, IsPermMat (U j)) (x y : G k γ r) :
    legRep U (x * y) = legRep U x * legRep U y := by
  ext a b
  simp only [legRep, Pi.mul_apply, wordEval_mul U hU, Matrix.mul_apply]
  rw [Finset.prod_univ_sum]
  rw [Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.prod_mul_distrib]

lemma legRep_isPerm (U : Fin k → Matrix V V ℝ) (hU : ∀ j, IsPermMat (U j)) (x : G k γ r) :
    IsPermMat (legRep U x) := by
  have h : ∀ l, ∃ σ : Equiv.Perm V, wordEval U (x l) = σ.permMatrix ℝ :=
    fun l => wordEval_isPerm U hU (x l)
  choose σ hσ using h
  refine ⟨Equiv.piCongrRight σ, ?_⟩
  ext a b
  simp only [legRep, hσ, permMatrix_apply']
  rw [Finset.prod_boole]
  simp only [Finset.mem_univ, true_implies]
  congr 1
  refine propext ⟨fun h => funext h, fun h l => ?_⟩
  have := congrFun h l
  simpa using this

/-- the tensor-leg representation as a homomorphism into the orthogonal group -/
noncomputable def piHom (U : Fin k → Matrix V V ℝ) (hU : ∀ j, IsPermMat (U j)) :
    G k γ r →* Matrix.orthogonalGroup (Leg γ r → V) ℝ where
  toFun x := ⟨legRep U x, (legRep_isPerm U hU x).orth⟩
  map_one' := Subtype.ext (legRep_one U)
  map_mul' x y := Subtype.ext (legRep_mul U hU x y)

lemma piHom_apply (U : Fin k → Matrix V V ℝ) (hU : ∀ j, IsPermMat (U j)) (x : G k γ r) :
    ((piHom U hU x : Matrix.orthogonalGroup (Leg γ r → V) ℝ) : Matrix (Leg γ r → V) (Leg γ r → V) ℝ) =
      legRep U x := rfl

lemma brOf_piHom (U : Fin k → Matrix V V ℝ) (hU : ∀ j, IsPermMat (U j)) :
    brOf (piHom (γ := γ) (r := r) U hU) = branch U := rfl

end leg

section fibre

/-- the fibre permutation matrices are permutation matrices, given the coloured-neighbour
structure of Proposition 5.1 -/
lemma rawPerm_isPerm (ℓ : ℕ)
    (h2 : ∀ v : Vfib ℓ, ∀ c : Fin 256, ∃! w : Vfib ℓ,
      (fibreGraph ℓ).Adj v w ∧ colour cK v.1 w.1 = cK c) (i : Fin 128) :
    IsPermMat (rawPerm ℓ i) := by
  classical
  let cc : Vfib ℓ → Fin 256 := fun v =>
    if v.1.1 = PL.P then (⟨2 * i.val, by omega⟩ : Fin 256) else (⟨2 * i.val + 1, by omega⟩ : Fin 256)
  choose f hf huniq using fun v => h2 v (cc v)
  have hadj : ∀ v w : Vfib ℓ, (fibreGraph ℓ).Adj v w ↔ (DK ℓ).Adj v.1 w.1 := fun v w => Iff.rfl
  have hbip : ∀ v w : Vfib ℓ, (fibreGraph ℓ).Adj v w → (v.1.1 = PL.P ↔ w.1.1 = PL.L) := by
    intro v w h
    rw [hadj] at h
    simp only [DK, coordGraph, SimpleGraph.fromRel_adj] at h
    rcases h.2 with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩
    · simp [h1, h2]
    · rw [h1, h2]; simp
  have hcol : ∀ v w : Vtx (4 * ℓ - 3) (Fin 256), colour cK v w = colour cK w v := by
    intro v w; simp [colour, add_comm]
  have hinj : Function.Injective f := by
    intro v v' hvv'
    have h1 := hf v
    have h2' := hf v'
    rw [hvv'] at h1
    -- both v and v' are neighbours of w = f v'
    have htag : v.1.1 = v'.1.1 := by
      have a1 := hbip v (f v') h1.1
      have a2 := hbip v' (f v') h2'.1
      cases hv : v.1.1 <;> cases hv' : v'.1.1 <;> simp_all
    have hcc : cc v = cc v' := by simp only [cc, htag]
    refine (h2 (f v') (cc v)).unique ⟨h1.1.symm, by rw [hcol]; exact h1.2⟩
      ⟨h2'.1.symm, by rw [hcol, hcc]; exact h2'.2⟩
  have hbij : Function.Bijective f := Finite.injective_iff_bijective.mp hinj
  set e := Equiv.ofBijective f hbij with he
  refine ⟨e.symm, ?_⟩
  ext w v
  rw [permMatrix_apply']
  have hiff : (e.symm w = v) ↔ ((DK ℓ).Adj v.1 w.1 ∧ colour cK v.1 w.1 = cK (cc v)) := by
    rw [Equiv.symm_apply_eq]
    constructor
    · rintro rfl
      exact hf v
    · intro h
      exact huniq v w h
  simp only [rawPerm, pairPerm]
  by_cases hc : e.symm w = v
  · rw [if_pos hc]; exact if_pos (hiff.mp hc)
  · rw [if_neg hc]; exact if_neg (fun h => hc (hiff.mpr h))

lemma encU_isPerm (m : ℕ)
    (h2 : ∀ v : Vfib (3 * m), ∀ c : Fin 256, ∃! w : Vfib (3 * m),
      (fibreGraph (3 * m)).Adj v w ∧ colour cK v.1 w.1 = cK c) (j : Fin 2048) :
    IsPermMat (encU m j) := by
  unfold encU
  exact ((rawPerm_isPerm _ h2 _).mul (rawPerm_isPerm _ h2 _)).mul (rawPerm_isPerm _ h2 _).inv

lemma vnU_isPerm (m : ℕ)
    (h2 : ∀ v : Vfib m, ∀ c : Fin 256, ∃! w : Vfib m,
      (fibreGraph m).Adj v w ∧ colour cK v.1 w.1 = cK c) (j : Fin 64) :
    IsPermMat (vnU m j) := rawPerm_isPerm _ h2 _

end fibre

section real

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- a real matrix whose complexification is positive semidefinite is positive semidefinite -/
lemma psd_of_toC {M : Matrix n n ℝ} (h : (toC M).PosSemidef) : M.PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec] at h ⊢
  refine ⟨?_, fun x => ?_⟩
  · ext i j
    have := congrFun (congrFun h.1 i) j
    simp only [toC, conjTranspose_apply, Matrix.map_apply, Complex.star_def, Complex.conj_ofReal] at this
    simpa using (Complex.ofReal_injective this)
  · have h2 := h.2 (fun i => (x i : ℂ))
    have e : star (fun i => (x i : ℂ)) ⬝ᵥ (toC M *ᵥ fun i => (x i : ℂ)) =
        ((star x ⬝ᵥ (M *ᵥ x) : ℝ) : ℂ) := by
      simp only [dotProduct, mulVec, toC, Matrix.map_apply, Pi.star_apply, Complex.star_def,
        Complex.conj_ofReal, star_trivial]
      push_cast; rfl
    rw [e] at h2
    exact Complex.zero_le_real.mp h2

lemma toC_eq_of_im {M : Matrix n n ℂ} (h : ∀ i j, (M i j).im = 0) : toC (M.map Complex.re) = M := by
  ext i j
  apply Complex.ext <;> simp [toC, h i j]

lemma toC_one_sub_mul (F : Matrix n n ℝ) : toC (1 - F * F) = 1 - toC F * toC F := by
  have h : toC (1 - F * F) = (1 - F * F).map (Complex.ofRealHom : ℝ →+* ℂ) := rfl
  have h2 : toC F = F.map (Complex.ofRealHom : ℝ →+* ℂ) := rfl
  rw [h, h2, Matrix.map_sub _ (fun a b => map_sub _ a b), Matrix.map_mul,
    Matrix.map_one _ (map_zero _) (map_one _)]

lemma ntr_toC (M : Matrix n n ℝ) : ntr (toC M) = ((ntr M : ℝ) : ℂ) := by
  simp [ntr, toC, Matrix.trace, Matrix.map_apply]

end real

end G21
end sec_Glue

section sec_Arith

open RenyiGapFreeGirth

namespace G21

lemma card_Br (r : ℕ) : Fintype.card (Br 2048 8 r) = 2 ^ (15 * r) := by
  simp [Br, Letter, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, pow_mul]

lemma Dpar_ge (r : ℕ) (hr : 1 ≤ r) : 32768 ≤ Dpar r := by
  unfold Dpar
  have : 2 ^ 15 ≤ 2 ^ (15 * r) := Nat.pow_le_pow_right (by norm_num) (by omega)
  simpa using this

lemma tPar_ge (p0 : ℝ) (r : ℕ) : 3 ≤ tPar p0 r := by unfold tPar; omega

lemma hPar_ge (p0 : ℝ) (r : ℕ) : 6 * (Dpar r - 1) + tPar p0 r ≤ hPar p0 r := by
  unfold hPar; exact le_max_right _ _

lemma hPar_pos (p0 : ℝ) (r : ℕ) : 1 ≤ hPar p0 r := by
  have := hPar_ge p0 r; have := tPar_ge p0 r; omega

lemma mPar_ge (p0 : ℝ) (r : ℕ) : 64 ≤ mPar p0 r := by
  unfold mPar; have := hPar_pos p0 r; omega

lemma Npar_eq (p0 : ℝ) (r : ℕ) : Npar p0 r = 36864 * r * hPar p0 r - 56 * r := by
  unfold Npar mPar
  have h1 := hPar_pos p0 r
  have h7 : 7 ≤ 72 * (64 * hPar p0 r) := by omega
  zify [h7, show 56 * r ≤ 36864 * r * hPar p0 r by nlinarith]
  ring

lemma thetaPar_pos {p0 : ℝ} (hp0 : 0 < p0) : 0 < thetaPar p0 := by
  unfold thetaPar; exact lt_min hp0 (by norm_num)

lemma sPar_ge1 (p0 : ℝ) (r : ℕ) : 30 * r + 16 ≤ sPar p0 r := by unfold sPar; exact le_max_left _ _

lemma sPar_ge2 (p0 : ℝ) (r : ℕ) : ((r : ℝ) + 16) / thetaPar p0 ≤ sPar p0 r := by
  unfold sPar
  have h1 : ((r : ℝ) + 16) / thetaPar p0 ≤ (⌈((r : ℝ) + 16) / thetaPar p0⌉₊ : ℝ) := Nat.le_ceil _
  have h2 : (⌈((r : ℝ) + 16) / thetaPar p0⌉₊ : ℝ) ≤ ((max (30 * r + 16) ⌈((r : ℝ) + 16) / thetaPar p0⌉₊ : ℕ) : ℝ) := by
    exact_mod_cast le_max_right _ _
  linarith

lemma sPar_le {p0 : ℝ} (hp0 : 0 < p0) (r : ℕ) :
    (sPar p0 r : ℝ) ≤ 30 * r + 17 + ((r : ℝ) + 16) / thetaPar p0 := by
  unfold sPar
  have hθ := thetaPar_pos hp0
  have hx : 0 ≤ ((r : ℝ) + 16) / thetaPar p0 := by positivity
  have hc : (⌈((r : ℝ) + 16) / thetaPar p0⌉₊ : ℝ) < ((r : ℝ) + 16) / thetaPar p0 + 1 :=
    Nat.ceil_lt_add_one hx
  rcases le_total (30 * r + 16) ⌈((r : ℝ) + 16) / thetaPar p0⌉₊ with h | h
  · rw [max_eq_right h]; linarith
  · rw [max_eq_left h]; push_cast; linarith

lemma Npar_bound {p0 : ℝ} (hp0 : 0 < p0) (r : ℕ) (hr : 1 ≤ r) :
    (Npar p0 r : ℝ) ≤
      9216 * r * 2 ^ (30 * r) + 36864 * r * (45 * r + 20 + ((r : ℝ) + 16) / min p0 (1 / 2)) := by
  have hD := Dpar_ge r hr
  set D := Dpar r with hDdef
  set t := tPar p0 r with htdef
  set h := hPar p0 r with hhdef
  -- N ≤ 36864 r h
  have hN : (Npar p0 r : ℝ) ≤ 36864 * r * h := by
    have : Npar p0 r ≤ 36864 * r * h := by
      rw [Npar_eq]; exact Nat.sub_le _ _
    exact_mod_cast this
  -- h ≤ d/4 + t
  have hd : ((dpar r : ℕ) : ℝ) = (D : ℝ) * ((D : ℝ) - 1) := by
    unfold dpar; rw [← hDdef]; push_cast [Nat.cast_sub (show 1 ≤ D by omega)]; ring
  have ht3 : (3 : ℝ) ≤ t := by exact_mod_cast tPar_ge p0 r
  have hh : (h : ℝ) ≤ (D : ℝ) * ((D : ℝ) - 1) / 4 + t := by
    have hDr : (32768 : ℝ) ≤ D := by exact_mod_cast hD
    simp only [hhdef, hPar]
    rcases le_total ⌈(((4 * dpar r + tPar p0 r + 3 : ℕ) : ℝ) / 16)⌉₊ (6 * (Dpar r - 1) + tPar p0 r) with hc | hc
    · rw [max_eq_right hc]
      push_cast [Nat.cast_sub (show 1 ≤ Dpar r by omega)]
      rw [← hDdef, ← htdef]
      nlinarith
    · rw [max_eq_left hc]
      set X : ℝ := (((4 * dpar r + tPar p0 r + 3 : ℕ) : ℝ) / 16) with hX
      have hx : (0 : ℝ) ≤ X := by positivity
      have h1 := Nat.ceil_lt_add_one hx
      have h2 : X = (4 * ((D : ℝ) * ((D : ℝ) - 1)) + t + 3) / 16 := by
        rw [hX]; push_cast; rw [hd, ← htdef]
      linarith
  -- d ≤ D²
  have hD2 : (D : ℝ) * ((D : ℝ) - 1) ≤ 2 ^ (30 * r) := by
    have hy : (D : ℝ) = (2 : ℝ) ^ (15 * r) := by rw [hDdef]; unfold Dpar; push_cast; rfl
    have h30 : (2 : ℝ) ^ (30 * r) = ((2 : ℝ) ^ (15 * r)) ^ 2 := by
      rw [← pow_mul]; congr 1; ring
    rw [hy, h30]
    have : (0 : ℝ) ≤ (2 : ℝ) ^ (15 * r) := by positivity
    nlinarith
  have htle : (t : ℝ) ≤ 45 * r + 20 + ((r : ℝ) + 16) / min p0 (1 / 2) := by
    have := sPar_le hp0 r
    simp only [htdef, tPar]
    push_cast
    unfold thetaPar at this
    linarith
  have hr0 : (0 : ℝ) ≤ r := by positivity
  calc (Npar p0 r : ℝ) ≤ 36864 * r * h := hN
    _ ≤ 36864 * r * ((D : ℝ) * ((D : ℝ) - 1) / 4 + t) := by gcongr
    _ = 9216 * r * ((D : ℝ) * ((D : ℝ) - 1)) + 36864 * r * t := by ring
    _ ≤ 9216 * r * 2 ^ (30 * r) + 36864 * r * (45 * r + 20 + ((r : ℝ) + 16) / min p0 (1 / 2)) := by
        gcongr

lemma delta_pos (p0 : ℝ) (r : ℕ) : 0 < deltaPar p0 r := by unfold deltaPar; positivity

lemma h78b (p0 : ℝ) (r : ℕ) :
    (Fintype.card (Br 2048 8 r) : ℝ) ^ 2 * deltaPar p0 r ≤ ((2 : ℝ) ^ 16)⁻¹ := by
  rw [card_Br]
  unfold deltaPar
  have hs := sPar_ge1 p0 r
  push_cast
  rw [← pow_mul, show 15 * r * 2 = 30 * r by ring]
  rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), inv_mul_eq_div,
    le_div_iff₀ (by positivity), ← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

lemma h78c {p0 : ℝ} (hp0 : 0 < p0) (r : ℕ) :
    deltaPar p0 r ^ min p0 (1 / 2) ≤ ((2 : ℝ) ^ (r + 16))⁻¹ := by
  have hθ : 0 < min p0 (1 / 2) := lt_min hp0 (by norm_num)
  have hs := sPar_ge2 p0 r
  unfold thetaPar at hs
  unfold deltaPar
  rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  rw [inv_le_inv₀ (by positivity) (by positivity), ← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have := (div_le_iff₀ hθ).mp hs
  push_cast
  linarith

end G21
end sec_Arith

open Matrix
open scoped ComplexOrder
open RenyiGapFreeGirth

namespace G21

/-- the twelve assertions of Theorem 2.1 for a fixed `r ≥ 1` -/
theorem main_r (p0 : ℝ) (hp0 : 0 < p0) (r : ℕ) (hr : 1 ≤ r) :
    IsChannel (PhiMain p0 r) ∧ HasRealAlgEntries (PhiMain p0 r) ∧
      (∀ s, ∃ σ : Equiv.Perm (InMain (mPar p0 r) r), Wpar p0 r s = σ.permMatrix ℝ) ∧
      (∀ i j, IsRealAlg (Fmain p0 r i j)) ∧
      ((Fmain p0 r).map Complex.re)ᵀ = (Fmain p0 r).map Complex.re ∧
      ((Fmain p0 r).map Complex.re).PosSemidef ∧ (1 - (Fmain p0 r).map Complex.re).PosSemidef ∧
      Fintype.card (InMain (mPar p0 r) r) = 2 ^ Npar p0 r ∧
      Fintype.card (Br 2048 8 r) = 2 ^ (15 * r) ∧
      Npar p0 r = 36864 * r * hPar p0 r - 56 * r ∧
      (∃ c : ℝ, (r : ℝ) / 2 < c ∧
        ∀ p : WithTop ℝ, (p0 : WithTop ℝ) ≤ p → c ≤ gap (PhiMain p0 r) p) ∧
      (Npar p0 r : ℝ) ≤
        9216 * r * 2 ^ (30 * r) + 36864 * r * (45 * r + 20 + ((r : ℝ) + 16) / min p0 (1 / 2)) := by
  set m := mPar p0 r with hmdef
  have hm64 : 64 ≤ m := mPar_ge p0 r
  have h51 := proposition_5_1 (3 * m) (by omega)
  have h2 : ∀ v : Vfib (3 * m), ∀ c : Fin 256, ∃! w : Vfib (3 * m),
      (fibreGraph (3 * m)).Adj v w ∧ colour cK v.1 w.1 = cK c := fun v => (h51.2.1 v).2
  have hcardV : Fintype.card (Vfib (3 * m)) = 2 ^ (24 * (3 * m) - 7) := h51.2.2.2.2.2.2
  have hU : ∀ j, IsPermMat (encU m j) := encU_isPerm m h2
  have h54 := ((proposition_5_4 m (by omega)).1 r hr).2.1
  have h63 := proposition_6_3 p0 hp0 r hr
  have h64 := proposition_6_4 p0 hp0 r hr
  set F : Matrix (InMain m r) (InMain m r) ℝ := (Fmain p0 r).map Complex.re with hFdef
  have hFim : ∀ i j, (Fmain p0 r i j).im = 0 := fun i j => (h63.2.2.2.1 i j).1
  have hFC : toC F = Fmain p0 r := toC_eq_of_im hFim
  have hFs : Fᵀ = F := by
    rw [hFdef, ← Matrix.transpose_map, h63.2.2.2.2.1]
  have hF0 : F.PosSemidef := psd_of_toC (by rw [hFC]; exact h63.2.2.2.2.2.1.posSemidef)
  have hF1 : (1 - F).PosSemidef := by
    apply psd_of_toC
    have : toC (1 - F) = 1 - toC F := by
      have h : toC (1 - F) = (1 - F).map (Complex.ofRealHom : ℝ →+* ℂ) := rfl
      have h' : toC F = F.map (Complex.ofRealHom : ℝ →+* ℂ) := rfl
      rw [h, h', Matrix.map_sub _ (fun a b => map_sub _ a b), Matrix.map_one _ (map_zero _) (map_one _)]
    rw [this, hFC]
    exact h63.2.2.2.2.2.2.1
  -- the representation
  let π : G 2048 8 r →* Matrix.orthogonalGroup (InMain m r) ℝ := piHom (γ := 8) (r := r) (encU m) hU
  have hbr : brOf π = Wpar p0 r := rfl
  have h62 : FourLetter (fun x => (π x : Matrix (InMain m r) (InMain m r) ℝ)) := h54
  have hcomp : Compress (brOf π) F (Cr r) (Brr r) := by rw [hbr]; exact h63.2.2.2.2.2.2.2.1
  have hδ := delta_pos p0 r
  have h78a : ((Fintype.card (Br 2048 8 r) : ℝ) + 1) * ntr (1 - F * F) ≤ deltaPar p0 r := by
    have h := h64.2.2
    rw [← hFC, ← toC_one_sub_mul, ntr_toC, Complex.ofReal_re] at h
    rw [card_Br]
    have : ((2 ^ (15 * r) : ℕ) : ℝ) = (Dpar r : ℝ) := by unfold Dpar; rfl
    rw [this]
    exact h.le
  have h47 := theorem_4_7 p0 hp0 r hr π h62 F hFs hF0 hF1 hcomp (deltaPar p0 r) hδ h78a
    (h78b p0 r) (h78c hp0 r)
  refine ⟨h63.2.2.2.2.2.2.2.2.1, h63.2.2.2.2.2.2.2.2.2, ?_, h63.2.2.2.1, hFs, hF0, hF1, ?_,
    card_Br r, Npar_eq p0 r, ?_, Npar_bound hp0 r hr⟩
  · intro s
    exact legRep_isPerm (encU m) hU (gs s)
  · show Fintype.card (Leg 8 r → Vfib (3 * m)) = 2 ^ Npar p0 r
    rw [Fintype.card_fun, hcardV, ← pow_mul]
    congr 1
    simp only [Leg, Fintype.card_prod, Fintype.card_fin, Npar, hmdef]
    have : 24 * (3 * mPar p0 r) = 72 * mPar p0 r := by ring
    rw [this]
    ring
  · refine ⟨(r : ℝ) / 2 + (16 * r - 1) / 16384, h47.2, fun p hp => ?_⟩
    exact h47.1 p hp

end G21

/-- **Theorem 2.1**, reduced to Propositions 5.1, 5.4, 6.3, 6.4 and Theorem 4.7. -/
theorem solution (p0 : ℝ) (hp0 : 0 < p0) :
    (∀ r : ℕ, 1 ≤ r →
      IsChannel (PhiMain p0 r) ∧ HasRealAlgEntries (PhiMain p0 r) ∧
      (∀ s, ∃ σ : Equiv.Perm (InMain (mPar p0 r) r), Wpar p0 r s = σ.permMatrix ℝ) ∧
      (∀ i j, IsRealAlg (Fmain p0 r i j)) ∧
      ((Fmain p0 r).map Complex.re)ᵀ = (Fmain p0 r).map Complex.re ∧
      ((Fmain p0 r).map Complex.re).PosSemidef ∧ (1 - (Fmain p0 r).map Complex.re).PosSemidef ∧
      Fintype.card (InMain (mPar p0 r) r) = 2 ^ Npar p0 r ∧
      Fintype.card (Br 2048 8 r) = 2 ^ (15 * r) ∧
      Npar p0 r = 36864 * r * hPar p0 r - 56 * r ∧
      (∃ c : ℝ, (r : ℝ) / 2 < c ∧
        ∀ p : WithTop ℝ, (p0 : WithTop ℝ) ≤ p → c ≤ gap (PhiMain p0 r) p) ∧
      (Npar p0 r : ℝ) ≤
        9216 * r * 2 ^ (30 * r) + 36864 * r * (45 * r + 20 + ((r : ℝ) + 16) / min p0 (1 / 2))) ∧
    (∀ g : ℝ, 0 < g → ∀ p : WithTop ℝ, (p0 : WithTop ℝ) ≤ p →
      g < gap (PhiMain p0 (rOf g)) p) := by
  refine ⟨fun r hr => G21.main_r p0 hp0 r hr, fun g hg p hp => ?_⟩
  have hr : 1 ≤ rOf g := by
    unfold rOf
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  obtain ⟨c, hc, hcp⟩ := (G21.main_r p0 hp0 (rOf g) hr).2.2.2.2.2.2.2.2.2.2.1
  have hg2 : g ≤ (rOf g : ℝ) / 2 := by
    unfold rOf
    have := Nat.le_ceil (2 * g)
    linarith
  linarith [hcp p hp]
