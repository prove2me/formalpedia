-- Prove2me | solution 1 for OneGateComplexity.proposition_9
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T06:57:31.452643+00:00
-- url     : https://prove2.me/submissions/69e76eff-22fb-468a-9983-5dae7e23ea2a

import Mathlib
import Definitions.hex_17.hex_39.Def_OneGateComplexity_Circuits

open Matrix MeasureTheory
open scoped ENNReal

namespace OneGateComplexity
namespace P9

/-- Pauli `Z` on qubit `a`. -/
noncomputable def Zq {n : ℕ} (a : Fin n) : Mat n :=
  Matrix.diagonal (fun x => if x a = 0 then (1 : ℂ) else -1)

/-- Agreement of two basis states off the two qubits of `e`. -/
def AgreeOff {n : ℕ} (e : Pair n) (x y : Idx n) : Prop :=
  ∀ k, k ≠ e.1.1 → k ≠ e.1.2 → x k = y k

lemma pair_ne {n : ℕ} (e : Pair n) : e.1.1 ≠ e.1.2 := ne_of_lt e.2

open Classical in
lemma embed2_apply {n : ℕ} (e : Pair n) (g : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (x y : Idx n) :
    embed2 e g x y = if AgreeOff e x y then g (x e.1.1, x e.1.2) (y e.1.1, y e.1.2) else 0 := by
  unfold embed2 AgreeOff
  split_ifs <;> rfl

/-- The basis state obtained from `x` by setting the two qubits of `e` to `u`. -/
def upd {n : ℕ} (e : Pair n) (x : Idx n) (u : Fin 2 × Fin 2) : Idx n :=
  Function.update (Function.update x e.1.1 u.1) e.1.2 u.2

lemma upd_fst {n : ℕ} (e : Pair n) (x : Idx n) (u : Fin 2 × Fin 2) : upd e x u e.1.1 = u.1 := by
  unfold upd
  rw [Function.update_of_ne (pair_ne e), Function.update_self]

lemma upd_snd {n : ℕ} (e : Pair n) (x : Idx n) (u : Fin 2 × Fin 2) : upd e x u e.1.2 = u.2 := by
  unfold upd
  rw [Function.update_self]

lemma upd_other {n : ℕ} (e : Pair n) (x : Idx n) (u : Fin 2 × Fin 2) (k : Fin n)
    (h1 : k ≠ e.1.1) (h2 : k ≠ e.1.2) : upd e x u k = x k := by
  unfold upd
  rw [Function.update_of_ne h2, Function.update_of_ne h1]

lemma agree_symm {n : ℕ} {e : Pair n} {x y : Idx n} (h : AgreeOff e x y) : AgreeOff e y x :=
  fun k h1 h2 => (h k h1 h2).symm

lemma agree_trans {n : ℕ} {e : Pair n} {x y z : Idx n} (h : AgreeOff e x y) (h' : AgreeOff e y z) :
    AgreeOff e x z :=
  fun k h1 h2 => (h k h1 h2).trans (h' k h1 h2)

lemma agree_upd {n : ℕ} (e : Pair n) (x : Idx n) (u : Fin 2 × Fin 2) : AgreeOff e (upd e x u) x :=
  fun k h1 h2 => upd_other e x u k h1 h2

open Classical in
lemma sum_fiber {n : ℕ} (e : Pair n) (x : Idx n) (F : Idx n → ℂ) :
    ∑ z, (if AgreeOff e z x then F z else 0) = ∑ u, F (upd e x u) := by
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun z => (z e.1.1, z e.1.2)) (upd e x) ?_ ?_ ?_ ?_ ?_
  · intro z _; exact Finset.mem_univ _
  · intro u _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact agree_upd e x u
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    funext k
    by_cases h2 : k = e.1.2
    · subst h2; rw [upd_snd]
    by_cases h1 : k = e.1.1
    · subst h1; rw [upd_fst]
    rw [upd_other e x _ k h1 h2, hz k h1 h2]
  · intro u _
    simp only [upd_fst, upd_snd]
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    congr 1
    funext k
    by_cases h2 : k = e.1.2
    · subst h2; rw [upd_snd]
    by_cases h1 : k = e.1.1
    · subst h1; rw [upd_fst]
    rw [upd_other e x _ k h1 h2, hz k h1 h2]

lemma eq_of_agree {n : ℕ} {e : Pair n} {x y : Idx n} (h : AgreeOff e x y)
    (h1 : x e.1.1 = y e.1.1) (h2 : x e.1.2 = y e.1.2) : x = y := by
  funext k
  by_cases k2 : k = e.1.2
  · subst k2; exact h2
  by_cases k1 : k = e.1.1
  · subst k1; exact h1
  exact h k k1 k2

open Classical in
lemma embed2_unitary {n : ℕ} (e : Pair n) (g : U4) :
    (embed2 e (g : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ))ᴴ *
      embed2 e (g : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) = 1 := by
  have hg : star (g : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) * g = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp g.2
  rw [Matrix.star_eq_conjTranspose] at hg
  ext x y
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, embed2_apply]
  by_cases hxy : AgreeOff e x y
  · have : ∀ z, (star (if AgreeOff e z x then (g : Matrix _ _ ℂ) (z e.1.1, z e.1.2) (x e.1.1, x e.1.2)
          else 0) * if AgreeOff e z y then (g : Matrix _ _ ℂ) (z e.1.1, z e.1.2) (y e.1.1, y e.1.2)
          else 0) = if AgreeOff e z x then
            star ((g : Matrix _ _ ℂ) (z e.1.1, z e.1.2) (x e.1.1, x e.1.2)) *
              (g : Matrix _ _ ℂ) (z e.1.1, z e.1.2) (y e.1.1, y e.1.2) else 0 := by
      intro z
      by_cases hz : AgreeOff e z x
      · rw [if_pos hz, if_pos (agree_trans hz hxy), if_pos hz]
      · rw [if_neg hz, if_neg hz, star_zero, zero_mul]
    simp_rw [this]
    rw [sum_fiber e x (fun z => star ((g : Matrix _ _ ℂ) (z e.1.1, z e.1.2) (x e.1.1, x e.1.2)) *
              (g : Matrix _ _ ℂ) (z e.1.1, z e.1.2) (y e.1.1, y e.1.2))]
    simp only [upd_fst, upd_snd]
    have h2 := congrFun (congrFun hg (x e.1.1, x e.1.2)) (y e.1.1, y e.1.2)
    rw [Matrix.mul_apply] at h2
    simp only [Matrix.conjTranspose_apply] at h2
    have hsum : ∑ u : Fin 2 × Fin 2, star ((g : Matrix _ _ ℂ) (u.1, u.2) (x e.1.1, x e.1.2)) *
        (g : Matrix _ _ ℂ) (u.1, u.2) (y e.1.1, y e.1.2) =
        ∑ u : Fin 2 × Fin 2, star ((g : Matrix _ _ ℂ) u (x e.1.1, x e.1.2)) *
        (g : Matrix _ _ ℂ) u (y e.1.1, y e.1.2) := rfl
    rw [hsum, h2]
    simp only [Matrix.one_apply]
    by_cases h : x = y
    · subst h; simp
    · rw [if_neg h, if_neg]
      intro h'
      apply h
      exact eq_of_agree hxy (congrArg Prod.fst h') (congrArg Prod.snd h')
  · have hne : x ≠ y := by
      rintro rfl; exact hxy (fun _ _ _ => rfl)
    rw [Matrix.one_apply, if_neg hne]
    apply Finset.sum_eq_zero
    intro z _
    by_cases hz : AgreeOff e z x
    · rw [if_neg (fun h => hxy (agree_trans (agree_symm hz) h)), mul_zero]
    · rw [if_neg hz, star_zero, zero_mul]

lemma gateMat_mem {n : ℕ} (G : Gate n) : gateMat G ∈ Matrix.unitaryGroup (Idx n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  exact embed2_unitary G.1 G.2

/-- The qubit support of a pair. -/
def supp {n : ℕ} (e : Pair n) : Finset (Fin n) := {e.1.1, e.1.2}

lemma zq_mul_comm {n : ℕ} (G : Gate n) (a : Fin n) (ha : a ∉ supp G.1) :
    gateMat G * Zq a = Zq a * gateMat G := by
  have h1 : a ≠ G.1.1.1 := fun h => ha (by simp [supp, h])
  have h2 : a ≠ G.1.1.2 := fun h => ha (by simp [supp, h])
  ext x y
  unfold Zq gateMat
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, embed2_apply]
  by_cases hxy : AgreeOff G.1 x y
  · rw [if_pos hxy, hxy a h1 h2, mul_comm]
  · rw [if_neg hxy, zero_mul, mul_zero]


lemma zq_mem {n : ℕ} (a : Fin n) : Zq a ∈ Matrix.unitaryGroup (Idx n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  unfold Zq
  rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  rw [← Matrix.diagonal_one]
  congr 1
  funext x
  by_cases h : x a = 0 <;> simp [h]

lemma prefixProd_mem {n T : ℕ} (ω : Fin T → Gate n) :
    ∀ m : ℕ, prefixProd gateMat ω m ∈ Matrix.unitaryGroup (Idx n) ℂ
  | 0 => by simp [prefixProd]
  | m + 1 => by
    simp only [prefixProd]
    refine mul_mem ?_ (prefixProd_mem ω m)
    split_ifs
    · exact gateMat_mem _
    · exact one_mem _

lemma step_comm {n T : ℕ} (ω : Fin T → Gate n) (a : Fin n) (m : ℕ)
    (h : ∀ hm : m < T, a ∉ supp (ω ⟨m, hm⟩).1) :
    (if hm : m < T then gateMat (ω ⟨m, hm⟩) else 1) * Zq a =
      Zq a * (if hm : m < T then gateMat (ω ⟨m, hm⟩) else 1) := by
  split_ifs with hm
  · exact zq_mul_comm _ a (h hm)
  · simp

lemma prefixProd_comm {n T : ℕ} (ω : Fin T → Gate n) (a : Fin n) :
    ∀ m : ℕ, (∀ i : Fin T, i.val < m → a ∉ supp (ω i).1) →
      prefixProd gateMat ω m * Zq a = Zq a * prefixProd gateMat ω m
  | 0, _ => by simp [prefixProd]
  | m + 1, h => by
    simp only [prefixProd]
    have h1 := step_comm ω a m (fun hm => h ⟨m, hm⟩ (by simp))
    have h2 := prefixProd_comm ω a m (fun i hi => h i (by omega))
    rw [Matrix.mul_assoc, h2, ← Matrix.mul_assoc, h1, Matrix.mul_assoc]

lemma prefixProd_decomp {n T : ℕ} (ω : Fin T → Gate n) (a : Fin n) (j : Fin T)
    (hiso : ∀ i : Fin T, i ≠ j → a ∉ supp (ω i).1) :
    ∀ m : ℕ, j.val < m → ∃ A : Mat n, A ∈ Matrix.unitaryGroup (Idx n) ℂ ∧ A * Zq a = Zq a * A ∧
      prefixProd gateMat ω m = A * gateMat (ω j) * prefixProd gateMat ω j.val := by
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hjm : j.val = m
    · refine ⟨1, one_mem _, by simp, ?_⟩
      simp only [prefixProd, Matrix.one_mul]
      have hmT : m < T := hjm ▸ j.2
      rw [dif_pos hmT]
      have : (⟨m, hmT⟩ : Fin T) = j := Fin.ext hjm.symm
      rw [this, hjm]
    · obtain ⟨A, hA, hAc, hAe⟩ := ih (by omega)
      refine ⟨(if hm : m < T then gateMat (ω ⟨m, hm⟩) else 1) * A, ?_, ?_, ?_⟩
      · refine mul_mem ?_ hA
        split_ifs
        · exact gateMat_mem _
        · exact one_mem _
      · have h1 := step_comm ω a m (fun hm => hiso ⟨m, hm⟩ (fun h => hjm (by rw [← h])))
        rw [Matrix.mul_assoc, hAc, ← Matrix.mul_assoc, h1, Matrix.mul_assoc]
      · simp only [prefixProd]
        rw [hAe]
        simp only [Matrix.mul_assoc]

lemma toE_mem_unitary {n : ℕ} {A : Mat n} (hA : A ∈ Matrix.unitaryGroup (Idx n) ℂ) :
    Matrix.toEuclideanCLM (n := Idx n) (𝕜 := ℂ) A ∈
      unitary (EuclideanSpace ℂ (Idx n) →L[ℂ] EuclideanSpace ℂ (Idx n)) := by
  rw [Unitary.mem_iff]
  have h1 : star A * A = 1 := Matrix.mem_unitaryGroup_iff'.mp hA
  have h2 : A * star A = 1 := Matrix.mem_unitaryGroup_iff.mp hA
  constructor
  · rw [← map_star, ← map_mul, h1, map_one]
  · rw [← map_star, ← map_mul, h2, map_one]

lemma norm_unitary_mulVec {n : ℕ} {A : Mat n} (hA : A ∈ Matrix.unitaryGroup (Idx n) ℂ)
    (w : Idx n → ℂ) :
    ‖(WithLp.toLp 2 (A *ᵥ w) : EuclideanSpace ℂ (Idx n))‖ =
      ‖(WithLp.toLp 2 w : EuclideanSpace ℂ (Idx n))‖ := by
  have := Unitary.norm_map ⟨_, toE_mem_unitary hA⟩ (WithLp.toLp 2 w : EuclideanSpace ℂ (Idx n))
  simpa using this

lemma norm_mulVec_le {n : ℕ} (M : Mat n) (w : Idx n → ℂ) :
    ‖(WithLp.toLp 2 (M *ᵥ w) : EuclideanSpace ℂ (Idx n))‖ ≤
      opNorm M * ‖(WithLp.toLp 2 w : EuclideanSpace ℂ (Idx n))‖ := by
  have := (Matrix.toEuclideanCLM (n := Idx n) (𝕜 := ℂ) M).le_opNorm
    (WithLp.toLp 2 w : EuclideanSpace ℂ (Idx n))
  simpa [opNorm] using this


/-- The good set of two-qubit gates. -/
def goodSet : Set U4 :=
  {g | 1 / 4 < ‖(g : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (1, 0) (0, 0)‖ ^ 2 +
    ‖(g : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (1, 1) (0, 0)‖ ^ 2}

lemma col_entry {n : ℕ} (e : Pair n) (g : U4) (u2 : Fin 2) :
    ((embed2 e (g : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) * Zq e.1.1 -
        Zq e.1.1 * embed2 e (g : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ))
      (upd e (fun _ => 0) (1, u2)) (fun _ => 0)) =
      2 * (g : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (1, u2) (0, 0) := by
  unfold Zq
  rw [Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, embed2_apply,
    if_pos (agree_upd e _ _), upd_fst, upd_snd]
  have : (1 : Fin 2) ≠ 0 := by decide
  simp only [if_true, if_neg this]
  ring

lemma key {n T : ℕ} (ω : Fin T → Gate n) (j : Fin T)
    (hiso : ∀ i : Fin T, i ≠ j → (ω j).1.1.1 ∉ supp (ω i).1)
    (hO : (ω j).2 ∈ goodSet) (W : Mat n)
    (hW : W * Zq (ω j).1.1.1 = Zq (ω j).1.1.1 * W) :
    1 / 2 < opNorm (circuitU ω - W) := by
  obtain ⟨A, hA, hAc, hAe⟩ := prefixProd_decomp ω (ω j).1.1.1 j hiso T j.2
  have hB : prefixProd gateMat ω j.val ∈ Matrix.unitaryGroup (Idx n) ℂ := prefixProd_mem ω j.val
  have hBc := prefixProd_comm ω (ω j).1.1.1 j.val
    (fun i hi => hiso i (fun h => by rw [h] at hi; omega))
  set B := prefixProd gateMat ω j.val with hB_def
  set G := gateMat (ω j) with hG_def
  set Z := Zq (ω j).1.1.1 with hZ_def
  have hU : circuitU ω = A * G * B := hAe
  set M := circuitU ω - W with hM_def
  have hX : M * Z - Z * M = A * (G * Z - Z * G) * B := by
    rw [hM_def, hU, sub_mul, mul_sub, hW]
    have h1 : A * G * B * Z = A * (G * Z) * B := by
      rw [Matrix.mul_assoc (A * G) B Z, hBc, ← Matrix.mul_assoc, Matrix.mul_assoc A G Z]
    have h2 : Z * (A * G * B) = A * (Z * G) * B := by
      rw [← Matrix.mul_assoc Z, ← Matrix.mul_assoc Z A G, ← hAc, Matrix.mul_assoc A Z G]
    rw [h1, h2, mul_sub, sub_mul]
    abel
  -- the test vector
  set y0 : Idx n := fun _ => 0 with hy0
  set δ : Idx n → ℂ := Pi.single y0 1 with hδ
  set v : Idx n → ℂ := Bᴴ *ᵥ δ with hv_def
  have hBstar : Bᴴ ∈ Matrix.unitaryGroup (Idx n) ℂ := by
    rw [← Matrix.star_eq_conjTranspose]; exact Unitary.star_mem hB
  have hδn : ‖(WithLp.toLp 2 δ : EuclideanSpace ℂ (Idx n))‖ = 1 := by
    rw [hδ, PiLp.toLp_single, PiLp.norm_single, norm_one]
  have hvn : ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Idx n))‖ = 1 := by
    rw [hv_def, norm_unitary_mulVec hBstar, hδn]
  have hBB : B * Bᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff.mp hB
  have hXv : (M * Z - Z * M) *ᵥ v = A *ᵥ ((G * Z - Z * G) *ᵥ δ) := by
    rw [hX, hv_def, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.mul_assoc (A * (G * Z - Z * G)) B Bᴴ, hBB, Matrix.mul_one]
  -- lower bound on the column
  have hcol : 1 < ‖(WithLp.toLp 2 ((G * Z - Z * G) *ᵥ δ) : EuclideanSpace ℂ (Idx n))‖ := by
    rw [EuclideanSpace.norm_eq]
    rw [Real.lt_sqrt zero_le_one]
    set x1 := upd (ω j).1 y0 (1, 0)
    set x2 := upd (ω j).1 y0 (1, 1)
    have hx12 : x1 ≠ x2 := by
      intro h
      have := congrFun h (ω j).1.1.2
      simp only [x1, x2, upd_snd] at this
      exact absurd this (by decide)
    have hsub : ({x1, x2} : Finset (Idx n)) ⊆ Finset.univ := Finset.subset_univ _
    have hge := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (f := fun x => ‖(WithLp.toLp 2 ((G * Z - Z * G) *ᵥ δ) : EuclideanSpace ℂ (Idx n)) x‖ ^ 2)
      (fun _ _ _ => sq_nonneg _)
    rw [Finset.sum_pair hx12] at hge
    have e1 : (WithLp.toLp 2 ((G * Z - Z * G) *ᵥ δ) : EuclideanSpace ℂ (Idx n)) x1 =
        2 * ((ω j).2 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (1, 0) (0, 0) := by
      rw [PiLp.toLp_apply, hδ, Matrix.mulVec_single_one, Matrix.col_apply]
      exact col_entry (ω j).1 (ω j).2 0
    have e2 : (WithLp.toLp 2 ((G * Z - Z * G) *ᵥ δ) : EuclideanSpace ℂ (Idx n)) x2 =
        2 * ((ω j).2 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (1, 1) (0, 0) := by
      rw [PiLp.toLp_apply, hδ, Matrix.mulVec_single_one, Matrix.col_apply]
      exact col_entry (ω j).1 (ω j).2 1
    rw [e1, e2] at hge
    simp only [norm_mul, mul_pow] at hge
    have h2 : ‖(2 : ℂ)‖ = 2 := by simp
    rw [h2] at hge
    have hO' := hO
    simp only [goodSet, Set.mem_setOf_eq] at hO'
    nlinarith
  -- upper bound
  have hle : ‖(WithLp.toLp 2 ((M * Z - Z * M) *ᵥ v) : EuclideanSpace ℂ (Idx n))‖ ≤
      2 * opNorm M := by
    rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, WithLp.toLp_sub]
    refine (norm_sub_le _ _).trans ?_
    have hZ : Z ∈ Matrix.unitaryGroup (Idx n) ℂ := zq_mem _
    have t1 := norm_mulVec_le M (Z *ᵥ v)
    rw [norm_unitary_mulVec hZ, hvn] at t1
    have t2 := norm_mulVec_le M v
    rw [hvn] at t2
    rw [norm_unitary_mulVec hZ]
    linarith
  rw [hXv, norm_unitary_mulVec hA] at hle
  linarith


open Classical in
/-- Isolated positions of a support sequence: supports disjoint from all other supports. -/
noncomputable def isoE {n T : ℕ} (e : Fin T → Pair n) : Finset (Fin T) :=
  Finset.univ.filter (fun j => ∀ i, i ≠ j → Disjoint (supp (e i)) (supp (e j)))

open Classical in
/-- Positions whose gate lies in the good set. -/
noncomputable def goodE {T : ℕ} (g : Fin T → U4) : Finset (Fin T) :=
  Finset.univ.filter (fun j => g j ∈ goodSet)

lemma fst_mem_supp {n : ℕ} (e : Pair n) : e.1.1 ∈ supp e := by simp [supp]

lemma det_bound {n T : ℕ} (ω : Fin T → Gate n) (r : ℕ)
    (hr : ApproxBy (1 / 2) (circuitU ω) r) :
    (isoE (fun i => (ω i).1) ∩ goodE (fun i => (ω i).2)).card ≤ 2 * r := by
  classical
  obtain ⟨W, hW⟩ := hr
  set f : Fin T → Fin n := fun j => (ω j).1.1.1 with hf
  have hmem : ∀ j ∈ isoE (fun i => (ω i).1) ∩ goodE (fun i => (ω i).2),
      f j ∈ Finset.univ.biUnion (fun k => supp (W k).1) := by
    intro j hj
    rw [Finset.mem_inter] at hj
    obtain ⟨hj1, hj2⟩ := hj
    simp only [isoE, Finset.mem_filter, Finset.mem_univ, true_and] at hj1
    simp only [goodE, Finset.mem_filter, Finset.mem_univ, true_and] at hj2
    by_contra hcon
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists] at hcon
    have hcomm := prefixProd_comm W (f j) r (fun i _ => hcon i)
    have hiso : ∀ i : Fin T, i ≠ j → (ω j).1.1.1 ∉ supp (ω i).1 := by
      intro i hij hin
      exact Finset.disjoint_left.mp (hj1 i hij) hin (fst_mem_supp _)
    have := key ω j hiso hj2 (circuitU W) hcomm
    linarith
  have hinj : Set.InjOn f ↑(isoE (fun i => (ω i).1) ∩ goodE (fun i => (ω i).2)) := by
    intro i hi j hj hij
    by_contra hne
    simp only [Finset.coe_inter, Set.mem_inter_iff, Finset.mem_coe, isoE, Finset.mem_filter,
      Finset.mem_univ, true_and] at hi hj
    have hd := hj.1 i hne
    have hij' : (ω i).1.1.1 = (ω j).1.1.1 := hij
    exact Finset.disjoint_left.mp hd (fst_mem_supp (ω i).1) (by rw [hij']; exact fst_mem_supp _)
  calc (isoE (fun i => (ω i).1) ∩ goodE (fun i => (ω i).2)).card
      ≤ (Finset.univ.biUnion (fun k => supp (W k).1)).card :=
        Finset.card_le_card_of_injOn f hmem hinj
    _ ≤ ∑ k, (supp (W k).1).card := Finset.card_biUnion_le
    _ ≤ ∑ _k : Fin r, 2 := Finset.sum_le_sum (fun k _ => Finset.card_le_two)
    _ = 2 * r := by simp [mul_comm]

lemma complexity_bound {n T : ℕ} (ω : Fin T → Gate n) (x : ℝ) (hx : 0 ≤ x)
    (h : (complexity (1 / 2) (circuitU ω) : ℝ≥0∞) ≤ ENNReal.ofReal x) :
    ((isoE (fun i => (ω i).1) ∩ goodE (fun i => (ω i).2)).card : ℝ) ≤ 2 * x := by
  set k := (isoE (fun i => (ω i).1) ∩ goodE (fun i => (ω i).2)).card with hk
  have hlow : (((k + 1) / 2 : ℕ) : ℕ∞) ≤ complexity (1 / 2) (circuitU ω) := by
    unfold complexity
    refine le_iInf₂ (fun r hr => ?_)
    have := det_bound ω r hr
    exact_mod_cast (show (k + 1) / 2 ≤ r by omega)
  have h2 : ((((k + 1) / 2 : ℕ) : ℕ∞) : ℝ≥0∞) ≤ ENNReal.ofReal x :=
    le_trans (ENat.toENNReal_le.mpr hlow) h
  rw [ENat.toENNReal_coe] at h2
  rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_le_ofReal_iff hx] at h2
  have : (k : ℝ) ≤ 2 * (((k + 1) / 2 : ℕ) : ℝ) := by
    exact_mod_cast (show k ≤ 2 * ((k + 1) / 2) by omega)
  linarith


/-- The set of qubits touched by a support sequence. -/
noncomputable def Uset {n T : ℕ} (e : Fin T → Pair n) : Finset (Fin n) :=
  Finset.univ.biUnion (fun j => supp (e j))

lemma card_supp {n : ℕ} (e : Pair n) : (supp e).card = 2 := Finset.card_pair (pair_ne e)

lemma double_count {n T : ℕ} (e : Fin T → Pair n) :
    2 * (Uset e).card + (T - (isoE e).card) ≤ 4 * T := by
  classical
  set U := Uset e with hU
  set m : Fin n → ℕ := fun q => (Finset.univ.filter (fun j => q ∈ supp (e j))).card with hm
  have hsuppU : ∀ j, supp (e j) ⊆ U := fun j =>
    Finset.subset_biUnion_of_mem (fun j => supp (e j)) (Finset.mem_univ j)
  have hsum : ∑ q ∈ U, m q = 2 * T := by
    have : ∑ q ∈ U, m q = ∑ j, (supp (e j)).card := by
      simp only [m, Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (hsuppU j)]
    rw [this]
    simp [card_supp, mul_comm]
  have hm1 : ∀ q ∈ U, 1 ≤ m q := by
    intro q hq
    simp only [U, Uset, Finset.mem_biUnion, Finset.mem_univ, true_and] at hq
    obtain ⟨j, hj⟩ := hq
    exact Finset.card_pos.mpr ⟨j, by simp [hj]⟩
  set U1 := U.filter (fun q => m q = 1) with hU1
  have hA : 2 * U.card ≤ 2 * T + U1.card := by
    have h1 : ∑ q ∈ U, 2 ≤ ∑ q ∈ U, (m q + if m q = 1 then 1 else 0) :=
      Finset.sum_le_sum (fun q hq => by have := hm1 q hq; split_ifs <;> omega)
    rw [Finset.sum_add_distrib, ← Finset.card_filter, Finset.sum_const, smul_eq_mul, hsum] at h1
    rw [hU1]
    omega
  have hB : U1.card + (T - (isoE e).card) ≤ 2 * T := by
    have hsub : U1 ⊆ Finset.univ.biUnion (fun j => supp (e j) ∩ U1) := by
      intro q hq
      have hqU : q ∈ U := Finset.mem_of_mem_filter q hq
      simp only [U, Uset, Finset.mem_biUnion, Finset.mem_univ, true_and] at hqU
      obtain ⟨j, hj⟩ := hqU
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_inter.mpr ⟨hj, hq⟩⟩
    have h1 : U1.card ≤ ∑ j, (supp (e j) ∩ U1).card :=
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have h2 : ∀ j, (supp (e j) ∩ U1).card ≤ if j ∈ isoE e then 2 else 1 := by
      intro j
      split_ifs with hj
      · exact (Finset.card_le_card Finset.inter_subset_left).trans (card_supp _).le
      · simp only [isoE, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hj
        obtain ⟨i, hij, hnd⟩ := hj
        rw [Finset.not_disjoint_iff] at hnd
        obtain ⟨q, hqi, hqj⟩ := hnd
        have hq2 : 2 ≤ m q := by
          have : ({i, j} : Finset (Fin T)) ⊆ Finset.univ.filter (fun k => q ∈ supp (e k)) := by
            intro k hk
            simp only [Finset.mem_insert, Finset.mem_singleton] at hk
            rcases hk with rfl | rfl <;> simp [hqi, hqj]
          have := Finset.card_le_card this
          rw [Finset.card_pair hij] at this
          exact this
        have hqU1 : q ∉ U1 := by
          intro h
          have := (Finset.mem_filter.mp h).2
          omega
        have hsub2 : supp (e j) ∩ U1 ⊆ (supp (e j)).erase q := by
          intro x hx
          rw [Finset.mem_inter] at hx
          exact Finset.mem_erase.mpr ⟨fun h => hqU1 (h ▸ hx.2), hx.1⟩
        have := Finset.card_le_card hsub2
        rw [Finset.card_erase_of_mem hqj, card_supp] at this
        exact this
    have h3 : ∑ j, (if j ∈ isoE e then 2 else 1) = 2 * (isoE e).card + (T - (isoE e).card) := by
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, mul_one]
      have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin T)))
        (fun j => j ∈ isoE e)
      rw [Finset.card_univ, Fintype.card_fin] at this
      have h4 : (Finset.univ.filter (fun j => j ∈ isoE e)).card = (isoE e).card := by
        rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
      rw [h4] at this ⊢
      omega
    have hiso_le : (isoE e).card ≤ T := by
      have := Finset.card_le_univ (isoE e)
      simpa using this
    have := (h1.trans (Finset.sum_le_sum (fun j _ => h2 j)))
    rw [h3] at this
    omega
  omega


open Classical in
/-- Pairs inside a set of qubits. -/
noncomputable def pairsIn {n : ℕ} (Q : Finset (Fin n)) : Finset (Pair n) :=
  Finset.univ.filter (fun p => p.1.1 ∈ Q ∧ p.1.2 ∈ Q)

lemma card_pairsIn_eq {n : ℕ} (Q : Finset (Fin n)) :
    (pairsIn Q).card = ((Q ×ˢ Q).filter (fun p : Fin n × Fin n => p.1 < p.2)).card := by
  classical
  apply Finset.card_bij (fun p _ => p.1)
  · intro p hp
    simp only [pairsIn, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp [hp.1, hp.2, p.2]
  · intro p1 _ p2 _ h; exact Subtype.ext h
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_product] at hb
    exact ⟨⟨b, hb.2⟩, by simp [pairsIn, hb.1.1, hb.1.2], rfl⟩

lemma two_mul_card_lt {n : ℕ} (Q : Finset (Fin n)) :
    2 * ((Q ×ˢ Q).filter (fun p : Fin n × Fin n => p.1 < p.2)).card =
      Q.card * Q.card - Q.card := by
  classical
  have hoff : Q.offDiag.card = Q.card * Q.card - Q.card := Finset.offDiag_card Q
  have hsplit : Q.offDiag = (Q ×ˢ Q).filter (fun p : Fin n × Fin n => p.1 < p.2) ∪
      (Q ×ˢ Q).filter (fun p : Fin n × Fin n => p.2 < p.1) := by
    ext p
    simp only [Finset.mem_offDiag, Finset.mem_union, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨h1, h2, h3⟩
      rcases lt_or_gt_of_ne h3 with h | h
      · exact Or.inl ⟨⟨h1, h2⟩, h⟩
      · exact Or.inr ⟨⟨h1, h2⟩, h⟩
    · rintro (⟨⟨h1, h2⟩, h⟩ | ⟨⟨h1, h2⟩, h⟩)
      · exact ⟨h1, h2, ne_of_lt h⟩
      · exact ⟨h1, h2, ne_of_gt h⟩
  have hdisj : Disjoint ((Q ×ˢ Q).filter (fun p : Fin n × Fin n => p.1 < p.2))
      ((Q ×ˢ Q).filter (fun p : Fin n × Fin n => p.2 < p.1)) := by
    rw [Finset.disjoint_filter]
    intro p _ h1 h2
    exact lt_asymm h1 h2
  have hswap : ((Q ×ˢ Q).filter (fun p : Fin n × Fin n => p.2 < p.1)).card =
      ((Q ×ˢ Q).filter (fun p : Fin n × Fin n => p.1 < p.2)).card := by
    apply Finset.card_bij (fun p _ => p.swap)
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    · intro p1 _ p2 _ h
      exact Prod.swap_injective h
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_product] at hb
      exact ⟨b.swap, by simp only [Finset.mem_filter, Finset.mem_product, Prod.fst_swap,
        Prod.snd_swap]; exact ⟨⟨hb.1.2, hb.1.1⟩, hb.2⟩, Prod.swap_swap b⟩
  rw [hsplit, Finset.card_union_of_disjoint hdisj, hswap] at hoff
  omega

lemma two_mul_card_pairsIn {n : ℕ} (Q : Finset (Fin n)) :
    2 * (pairsIn Q).card = Q.card * Q.card - Q.card := by
  rw [card_pairsIn_eq, two_mul_card_lt]

lemma two_mul_card_pair (n : ℕ) : 2 * Fintype.card (Pair n) = n * n - n := by
  have h := two_mul_card_pairsIn (Finset.univ : Finset (Fin n))
  have h2 : pairsIn (Finset.univ : Finset (Fin n)) = Finset.univ := by
    ext p; simp [pairsIn]
  rw [h2, Finset.card_univ, Finset.card_univ, Fintype.card_fin] at h
  exact h

lemma real_bound (n s T : ℕ) (β : ℝ) (hβ : 0 ≤ β) (hsn : s ≤ n) (hs2T : s ≤ 2 * T)
    (h4 : T ≤ 4 * (2 * T - s)) (hn : 0 < n)
    (hTn : (2 * T : ℝ) ≤ Real.exp (-(4 * (β + 2))) * n) :
    (n.choose s : ℝ) * (((s : ℝ) / n) ^ 2) ^ T ≤ Real.exp (-(β * T)) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  set ρ := Real.exp (-(4 * (β + 2))) with hρ
  have hρpos : 0 < ρ := Real.exp_pos _
  have hsn' : (s : ℝ) / n ≤ ρ := by
    rw [div_le_iff₀ hnR]
    have : (s : ℝ) ≤ 2 * T := by exact_mod_cast hs2T
    linarith
  have hs0 : (0 : ℝ) ≤ (s : ℝ) / n := by positivity
  -- choose bound
  have hch : (n.choose s : ℝ) ≤ (n : ℝ) ^ s / s.factorial := Nat.choose_le_pow_div s n
  have hfac : (s : ℝ) ^ s / s.factorial ≤ Real.exp s := Real.pow_div_factorial_le_exp (s : ℝ) (by positivity) s
  have hm : 2 * T = s + (2 * T - s) := by omega
  have hpow : (((s : ℝ) / n) ^ 2) ^ T = ((s : ℝ) / n) ^ s * ((s : ℝ) / n) ^ (2 * T - s) := by
    rw [← pow_mul, ← pow_add]; congr 1
  have key1 : (n : ℝ) ^ s / s.factorial * ((s : ℝ) / n) ^ s = (s : ℝ) ^ s / s.factorial := by
    rw [div_pow]
    field_simp
  have hrest : ((s : ℝ) / n) ^ (2 * T - s) ≤ ρ ^ (2 * T - s) :=
    pow_le_pow_left₀ hs0 hsn' _
  have hρpow : ρ ^ (2 * T - s) = Real.exp (-(4 * (β + 2)) * ((2 * T - s : ℕ) : ℝ)) := by
    rw [hρ, ← Real.exp_nat_mul]; ring_nf
  have h4R : (T : ℝ) ≤ 4 * ((2 * T - s : ℕ) : ℝ) := by exact_mod_cast h4
  have hsR : (s : ℝ) ≤ 2 * T := by exact_mod_cast hs2T
  calc (n.choose s : ℝ) * (((s : ℝ) / n) ^ 2) ^ T
      ≤ (n : ℝ) ^ s / s.factorial * (((s : ℝ) / n) ^ 2) ^ T := by
        apply mul_le_mul_of_nonneg_right hch; positivity
    _ = (s : ℝ) ^ s / s.factorial * ((s : ℝ) / n) ^ (2 * T - s) := by
        rw [hpow, ← mul_assoc, key1]
    _ ≤ Real.exp s * ρ ^ (2 * T - s) := by
        apply mul_le_mul hfac hrest (by positivity) (Real.exp_pos _).le
    _ = Real.exp (s + -(4 * (β + 2)) * ((2 * T - s : ℕ) : ℝ)) := by
        rw [hρpow, ← Real.exp_add]
    _ ≤ Real.exp (-(β * T)) := by
        apply Real.exp_le_exp.mpr
        have hβ' : -(4 * (β + 2)) * ((2 * T - s : ℕ) : ℝ) ≤ -((β + 2) * T) := by
          have hm0 : (0 : ℝ) ≤ ((2 * T - s : ℕ) : ℝ) := Nat.cast_nonneg _
          nlinarith
        linarith


lemma ratio_le {n : ℕ} (Q : Finset (Fin n)) (hQn : Q.card ≤ n) (hn : 2 ≤ n) :
    ((pairsIn Q).card : ℝ≥0∞) / (Fintype.card (Pair n) : ℝ≥0∞) ≤
      ENNReal.ofReal (((Q.card : ℝ) / n) ^ 2) := by
  set a := (pairsIn Q).card
  set b := Fintype.card (Pair n)
  set q := Q.card
  have ha := two_mul_card_pairsIn Q
  have hb := two_mul_card_pair n
  have hq1 : q ≤ q * q := Nat.le_mul_self q
  have hn1 : n ≤ n * n := Nat.le_mul_self n
  have haR : (2 * a : ℝ) = (q : ℝ) * q - q := by
    have : ((2 * a : ℕ) : ℝ) = ((q * q - q : ℕ) : ℝ) := by rw [ha]
    push_cast [Nat.cast_sub hq1] at this
    linarith
  have hbR : (2 * b : ℝ) = (n : ℝ) * n - n := by
    have : ((2 * b : ℕ) : ℝ) = ((n * n - n : ℕ) : ℝ) := by rw [hb]
    push_cast [Nat.cast_sub hn1] at this
    linarith
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hqn : (q : ℝ) ≤ n := by exact_mod_cast hQn
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  have hbpos : (0 : ℝ) < b := by nlinarith
  rw [← ENNReal.ofReal_natCast a, ← ENNReal.ofReal_natCast b, ← ENNReal.ofReal_div_of_pos hbpos]
  apply ENNReal.ofReal_le_ofReal
  rw [div_pow, div_le_div_iff₀ hbpos (by positivity)]
  nlinarith [mul_nonneg hq0 (sub_nonneg.mpr hqn), mul_nonneg (mul_nonneg hq0 (sub_nonneg.mpr hqn)) (by linarith : (0:ℝ) ≤ n)]

lemma partA (n T : ℕ) (β : ℝ) (hβ : 0 ≤ β) (hT : 1 ≤ T)
    (hTn : (T : ℝ) ≤ Real.exp (-(4 * (β + 2))) / 2 * n) :
    (Measure.pi (fun _ : Fin T => ProbabilityTheory.uniformOn (Set.univ : Set (Pair n))))
      {e | 2 * (isoE e).card < T} ≤ ENNReal.ofReal (Real.exp (-(β * T))) := by
  classical
  set s := 7 * T / 4 with hs
  have hρle : Real.exp (-(4 * (β + 2))) ≤ 1 := by
    rw [Real.exp_le_one_iff]; linarith
  have hρpos : 0 < Real.exp (-(4 * (β + 2))) := Real.exp_pos _
  have hTR : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have h2Tn : (2 * T : ℝ) ≤ n := by nlinarith
  have h2T : 2 * T ≤ n := by exact_mod_cast h2Tn
  have hn2 : 2 ≤ n := by omega
  have hsn : s ≤ n := by omega
  have hsub : {e : Fin T → Pair n | 2 * (isoE e).card < T} ⊆
      ⋃ Q ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
        Set.univ.pi (fun _ : Fin T => (↑(pairsIn Q) : Set (Pair n))) := by
    intro e he
    simp only [Set.mem_setOf_eq] at he
    have hdc := double_count e
    have hiso_le : (isoE e).card ≤ T := by
      have := Finset.card_le_univ (isoE e)
      simpa using this
    have hU : (Uset e).card ≤ s := by omega
    obtain ⟨Q, hUQ, _, hQ⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ (Uset e)) hU
      (by simp [hsn])
    simp only [Set.mem_iUnion]
    refine ⟨Q, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hQ⟩, ?_⟩
    intro j _
    have h1 : (e j).1.1 ∈ Uset e := by
      simp only [Uset, Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨j, by simp [supp]⟩
    have h2 : (e j).1.2 ∈ Uset e := by
      simp only [Uset, Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨j, by simp [supp]⟩
    simp only [pairsIn, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
    exact ⟨hUQ h1, hUQ h2⟩
  have hterm : ∀ Q ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
      (Measure.pi (fun _ : Fin T => ProbabilityTheory.uniformOn (Set.univ : Set (Pair n))))
        (Set.univ.pi (fun _ : Fin T => (↑(pairsIn Q) : Set (Pair n)))) ≤
        ENNReal.ofReal ((((s : ℝ) / n) ^ 2) ^ T) := by
    intro Q hQ
    rw [Finset.mem_powersetCard] at hQ
    rw [Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ENNReal.ofReal_pow (by positivity)]
    apply pow_le_pow_left₀ (zero_le)
    rw [ProbabilityTheory.uniformOn_univ, Measure.count_apply_finset]
    have := ratio_le Q (hQ.2 ▸ hsn) hn2
    rw [hQ.2] at this
    exact this
  calc (Measure.pi (fun _ : Fin T => ProbabilityTheory.uniformOn (Set.univ : Set (Pair n))))
        {e | 2 * (isoE e).card < T}
      ≤ (Measure.pi (fun _ : Fin T => ProbabilityTheory.uniformOn (Set.univ : Set (Pair n))))
        (⋃ Q ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
          Set.univ.pi (fun _ : Fin T => (↑(pairsIn Q) : Set (Pair n)))) := measure_mono hsub
    _ ≤ ∑ Q ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
          (Measure.pi (fun _ : Fin T => ProbabilityTheory.uniformOn (Set.univ : Set (Pair n))))
            (Set.univ.pi (fun _ : Fin T => (↑(pairsIn Q) : Set (Pair n)))) :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ _Q ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
          ENNReal.ofReal ((((s : ℝ) / n) ^ 2) ^ T) := Finset.sum_le_sum hterm
    _ = ENNReal.ofReal ((n.choose s : ℝ) * (((s : ℝ) / n) ^ 2) ^ T) := by
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (Real.exp (-(β * T))) := by
        apply ENNReal.ofReal_le_ofReal
        apply real_bound n s T β hβ hsn (by omega) (by omega) (by omega)
        linarith


lemma goodSet_open : IsOpen goodSet := by
  apply isOpen_lt continuous_const
  have hc : ∀ i j : Fin 2 × Fin 2,
      Continuous (fun g : U4 => (g : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) i j) :=
    fun i j => (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)
  exact ((hc _ _).norm.pow 2).add ((hc _ _).norm.pow 2)

lemma goodSet_meas : MeasurableSet goodSet := goodSet_open.measurableSet

/-- `X ⊗ I` on two qubits. -/
noncomputable def Xg : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  fun x y => if x.1 ≠ y.1 ∧ x.2 = y.2 then 1 else 0

lemma Xg_mem : Xg ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Xg, Matrix.one_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp

lemma goodSet_nonempty : goodSet.Nonempty := by
  refine ⟨⟨Xg, Xg_mem⟩, ?_⟩
  simp only [goodSet, Set.mem_setOf_eq, Xg]
  norm_num

lemma haar_good_pos : 0 < (QAdvFew.PoQOracle.Supplement.haarU (Fin 2 × Fin 2)) goodSet := by
  unfold QAdvFew.PoQOracle.Supplement.haarU
  exact goodSet_open.measure_pos _ goodSet_nonempty

lemma chernoff (T : ℕ) (S : Finset (Fin T)) (k : ℝ) :
    (Measure.pi (fun _ : Fin T => QAdvFew.PoQOracle.Supplement.haarU (Fin 2 × Fin 2)))
      {g | ((S ∩ goodE g).card : ℝ) ≤ k} ≤
    ENNReal.ofReal (Real.exp k * (1 - (1 - Real.exp (-1)) *
      (QAdvFew.PoQOracle.Supplement.haarU (Fin 2 × Fin 2)).real goodSet) ^ S.card) := by
  classical
  set ν := QAdvFew.PoQOracle.Supplement.haarU (Fin 2 × Fin 2) with hν
  set μ := Measure.pi (fun _ : Fin T => ν) with hμ
  set p := ν.real goodSet with hp
  set h : Fin T → U4 → ℝ := fun j x =>
    if j ∈ S then (if x ∈ goodSet then Real.exp (-1) else 1) else 1 with hh
  have hhj : ∀ j (g : Fin T → U4), h j (g j) = if j ∈ S ∩ goodE g then Real.exp (-1) else 1 := by
    intro j g
    simp only [hh, Finset.mem_inter, goodE, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h1 : j ∈ S <;> by_cases h2 : g j ∈ goodSet <;> simp [h1, h2]
  have hprod : ∀ g : Fin T → U4, ∏ j, h j (g j) = Real.exp (-((S ∩ goodE g).card : ℝ)) := by
    intro g
    simp_rw [hhj]
    rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const, ← Real.exp_nat_mul]
    ring_nf
  have hset : {g : Fin T → U4 | ((S ∩ goodE g).card : ℝ) ≤ k} =
      {g | Real.exp (-k) ≤ ∏ j, h j (g j)} := by
    ext g
    simp only [Set.mem_setOf_eq, hprod, Real.exp_le_exp]
    constructor <;> intro H <;> linarith
  have hmeas_h : ∀ j, Measurable (h j) := by
    intro j
    simp only [hh]
    split_ifs
    · exact Measurable.ite goodSet_meas measurable_const measurable_const
    · exact measurable_const
  have hnn : ∀ j x, 0 ≤ h j x := by
    intro j x; simp only [hh]; split_ifs <;> positivity
  have hle1 : ∀ j x, h j x ≤ 1 := by
    intro j x; simp only [hh]
    split_ifs
    · exact Real.exp_le_one_iff.mpr (by norm_num)
    · exact le_rfl
    · exact le_rfl
  have hF_meas : Measurable (fun g : Fin T → U4 => ∏ j, h j (g j)) :=
    Finset.measurable_prod _ (fun j _ => (hmeas_h j).comp (measurable_pi_apply j))
  have hF_int : Integrable (fun g : Fin T → U4 => ∏ j, h j (g j)) μ := by
    refine (integrable_const (1 : ℝ)).mono' hF_meas.aestronglyMeasurable (ae_of_all _ ?_)
    intro g
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg (fun j _ => hnn j (g j)))]
    exact Finset.prod_le_one (fun j _ => hnn j (g j)) (fun j _ => hle1 j (g j))
  have hint_h : ∀ j, ∫ x, h j x ∂ν = if j ∈ S then 1 - (1 - Real.exp (-1)) * p else 1 := by
    intro j
    simp only [hh]
    split_ifs with hj
    · have : (fun x : U4 => if x ∈ goodSet then Real.exp (-1) else 1) =
          fun x => goodSet.indicator (fun _ => Real.exp (-1) - 1) x + 1 := by
        funext x; by_cases hx : x ∈ goodSet <;> simp [hx]
      rw [this, integral_add ((integrable_const _).indicator goodSet_meas) (integrable_const _),
        integral_indicator_const _ goodSet_meas, integral_const]
      simp only [probReal_univ, smul_eq_mul]
      rw [← hp]; ring
    · simp
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := μ)
    (ae_of_all _ (fun g => Finset.prod_nonneg (fun j _ => hnn j (g j)))) hF_int (Real.exp (-k))
  rw [integral_fintype_prod_eq_prod] at hmarkov
  simp_rw [hint_h] at hmarkov
  rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const] at hmarkov
  rw [hset, ← ofReal_measureReal]
  apply ENNReal.ofReal_le_ofReal
  have hek : Real.exp k * Real.exp (-k) = 1 := by rw [← Real.exp_add]; simp
  have hpos : 0 < Real.exp (-k) := Real.exp_pos _
  calc μ.real {g | Real.exp (-k) ≤ ∏ j, h j (g j)}
      = Real.exp k * (Real.exp (-k) * μ.real {g | Real.exp (-k) ≤ ∏ j, h j (g j)}) := by
        rw [← mul_assoc, hek, one_mul]
    _ ≤ Real.exp k * (1 - (1 - Real.exp (-1)) * p) ^ S.card := by
        apply mul_le_mul_of_nonneg_left hmarkov (Real.exp_pos _).le


lemma chernoff_real (T : ℕ) (S : Finset (Fin T)) (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hS : T ≤ 2 * S.card) :
    Real.exp (2 * ((1 - Real.exp (-1)) * p / 2 / 4 * T)) *
        (1 - (1 - Real.exp (-1)) * p) ^ S.card ≤
      Real.exp (-(2 * ((1 - Real.exp (-1)) * p / 2 / 4) * T)) := by
  set κ := (1 - Real.exp (-1)) * p / 2 with hκ
  have he1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have he0 : 0 < Real.exp (-1) := Real.exp_pos _
  have h1 : 0 ≤ 1 - (1 - Real.exp (-1)) * p := by nlinarith
  have h2 : 1 - (1 - Real.exp (-1)) * p ≤ Real.exp (-(2 * κ)) := by
    have := Real.add_one_le_exp (-(2 * κ))
    rw [hκ] at this ⊢
    linarith
  have h3 : (1 - (1 - Real.exp (-1)) * p) ^ S.card ≤ Real.exp (-(2 * κ)) ^ S.card :=
    pow_le_pow_left₀ h1 h2 _
  have h4 : Real.exp (-(2 * κ)) ^ S.card = Real.exp (S.card * (-(2 * κ))) := by
    rw [← Real.exp_nat_mul]
  have hSR : (T : ℝ) ≤ 2 * S.card := by exact_mod_cast hS
  have hκ0 : 0 < κ := by rw [hκ]; have : 0 < 1 - Real.exp (-1) := by linarith
                         positivity
  have h5 : Real.exp (S.card * (-(2 * κ))) ≤ Real.exp (-(κ * T)) := by
    apply Real.exp_le_exp.mpr; nlinarith
  calc Real.exp (2 * (κ / 4 * T)) * (1 - (1 - Real.exp (-1)) * p) ^ S.card
      ≤ Real.exp (2 * (κ / 4 * T)) * Real.exp (-(κ * T)) := by
        apply mul_le_mul_of_nonneg_left (h3.trans (h4 ▸ h5)) (Real.exp_pos _).le
    _ = Real.exp (-(2 * (κ / 4) * T)) := by rw [← Real.exp_add]; ring_nf

end P9

open P9 in
theorem prop9_main : ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ c : ℝ, 0 < c ∧ ∃ a : ℝ, 0 < a ∧
    ∀ n T : ℕ, 2 ≤ T → (T : ℝ) ≤ c₀ * n →
      (circuitLaw n T).real
          {ω | (complexity (1 / 2) (circuitU ω) : ℝ≥0∞) ≤ ENNReal.ofReal (c * T)} ≤
        Real.exp (-(a * T)) := by
  classical
  set ν := QAdvFew.PoQOracle.Supplement.haarU (Fin 2 × Fin 2) with hν
  set p := ν.real goodSet with hp
  have hp_pos : 0 < p := ENNReal.toReal_pos haar_good_pos.ne' (measure_ne_top _ _)
  have hp_le : p ≤ 1 := measureReal_le_one
  have he1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  set κ := (1 - Real.exp (-1)) * p / 2 with hκ
  have hκpos : 0 < κ := by
    have : 0 < 1 - Real.exp (-1) := by linarith
    positivity
  set a := κ / 4 with ha
  have hapos : 0 < a := by positivity
  set δ := 1 - Real.exp (-a) with hδ
  have hδpos : 0 < δ := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hδle : δ ≤ 1 := by have := Real.exp_pos (-a); linarith
  set L := -Real.log δ with hL
  have hL0 : 0 ≤ L := neg_nonneg.mpr (Real.log_nonpos hδpos.le hδle)
  have hexpL : Real.exp (-L) = δ := by rw [hL, neg_neg, Real.exp_log hδpos]
  set β := a + L with hβ
  have hβ0 : 0 ≤ β := by linarith
  set c₀ := Real.exp (-(4 * (β + 2))) / 2 with hc₀
  refine ⟨c₀, by positivity, a, hapos, a, hapos, ?_⟩
  intro n T hT hTn
  have hT1 : 1 ≤ T := by omega
  have hTR : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have hc0le : c₀ ≤ 1 / 2 := by
    have : Real.exp (-(4 * (β + 2))) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    rw [hc₀]; linarith
  have hn4 : (4 : ℝ) ≤ n := by
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    nlinarith
  have hn2 : 2 ≤ n := by
    have : (2 : ℝ) ≤ n := by linarith
    exact_mod_cast this
  have : Nonempty (Pair n) := ⟨⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [Fin.lt_def]⟩⟩
  set μe := Measure.pi (fun _ : Fin T => ProbabilityTheory.uniformOn (Set.univ : Set (Pair n)))
    with hμe
  set μg := Measure.pi (fun _ : Fin T => ν) with hμg
  have hφ := measurePreserving_arrowProdEquivProdArrow (Pair n) U4 (Fin T)
    (fun _ => ProbabilityTheory.uniformOn (Set.univ : Set (Pair n))) (fun _ => ν)
  set φ := MeasurableEquiv.arrowProdEquivProdArrow (Pair n) U4 (Fin T) with hφdef
  have hcl : circuitLaw n T = Measure.pi (fun _ : Fin T =>
      (ProbabilityTheory.uniformOn (Set.univ : Set (Pair n))).prod ν) := rfl
  set B₁ : Set ((Fin T → Pair n) × (Fin T → U4)) := {q | 2 * (isoE q.1).card < T} with hB₁
  set B₂ : Set ((Fin T → Pair n) × (Fin T → U4)) :=
    {q | T ≤ 2 * (isoE q.1).card ∧ ((isoE q.1 ∩ goodE q.2).card : ℝ) ≤ 2 * (a * T)} with hB₂
  have hsub : {ω : Fin T → Gate n | (complexity (1 / 2) (circuitU ω) : ℝ≥0∞) ≤
      ENNReal.ofReal (a * T)} ⊆ φ ⁻¹' (B₁ ∪ B₂) := by
    intro ω hω
    have hb := complexity_bound ω (a * T) (by positivity) hω
    have e1 : (φ ω).1 = fun i => (ω i).1 := rfl
    have e2 : (φ ω).2 = fun i => (ω i).2 := rfl
    show (φ ω) ∈ B₁ ∪ B₂
    simp only [hB₁, hB₂, Set.mem_union, Set.mem_setOf_eq, e1, e2]
    by_cases h : 2 * (isoE (fun i => (ω i).1)).card < T
    · exact Or.inl h
    · exact Or.inr ⟨by omega, hb⟩
  have hB1 : (μe.prod μg) B₁ ≤ ENNReal.ofReal (Real.exp (-(β * T))) := by
    have : B₁ = {e : Fin T → Pair n | 2 * (isoE e).card < T} ×ˢ Set.univ := by
      ext q; simp [hB₁]
    rw [this, Measure.prod_prod, measure_univ, mul_one]
    exact partA n T β hβ0 hT1 (by rw [hc₀] at hTn; exact hTn)
  have hB2 : (μe.prod μg) B₂ ≤ ENNReal.ofReal (Real.exp (-(2 * a * T))) := by
    set F := (Finset.univ : Finset (Finset (Fin T))).filter (fun S => T ≤ 2 * S.card) with hF
    have hsub2 : B₂ ⊆ ⋃ S ∈ F, ((fun e : Fin T → Pair n => isoE e) ⁻¹' {S}) ×ˢ
        {g : Fin T → U4 | ((S ∩ goodE g).card : ℝ) ≤ 2 * (a * T)} := by
      intro q hq
      simp only [Set.mem_iUnion]
      refine ⟨isoE q.1, by simp [hF, hq.1], ?_⟩
      exact ⟨rfl, hq.2⟩
    have hterm : ∀ S ∈ F, (μe.prod μg) (((fun e : Fin T → Pair n => isoE e) ⁻¹' {S}) ×ˢ
        {g : Fin T → U4 | ((S ∩ goodE g).card : ℝ) ≤ 2 * (a * T)}) ≤
        μe ((fun e : Fin T → Pair n => isoE e) ⁻¹' {S}) *
          ENNReal.ofReal (Real.exp (-(2 * a * T))) := by
      intro S hS
      rw [Measure.prod_prod]
      gcongr
      refine (chernoff T S (2 * (a * T))).trans (ENNReal.ofReal_le_ofReal ?_)
      have hS' : T ≤ 2 * S.card := (Finset.mem_filter.mp hS).2
      exact chernoff_real T S p hp_pos hp_le hS'
    calc (μe.prod μg) B₂
        ≤ (μe.prod μg) (⋃ S ∈ F, ((fun e : Fin T → Pair n => isoE e) ⁻¹' {S}) ×ˢ
          {g : Fin T → U4 | ((S ∩ goodE g).card : ℝ) ≤ 2 * (a * T)}) := measure_mono hsub2
      _ ≤ ∑ S ∈ F, (μe.prod μg) (((fun e : Fin T → Pair n => isoE e) ⁻¹' {S}) ×ˢ
          {g : Fin T → U4 | ((S ∩ goodE g).card : ℝ) ≤ 2 * (a * T)}) :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ S ∈ F, μe ((fun e : Fin T → Pair n => isoE e) ⁻¹' {S}) *
          ENNReal.ofReal (Real.exp (-(2 * a * T))) := Finset.sum_le_sum hterm
      _ = μe ((fun e : Fin T → Pair n => isoE e) ⁻¹' ↑F) *
          ENNReal.ofReal (Real.exp (-(2 * a * T))) := by
          rw [← Finset.sum_mul, sum_measure_preimage_singleton F
            (fun S _ => (Set.toFinite _).measurableSet)]
      _ ≤ 1 * ENNReal.ofReal (Real.exp (-(2 * a * T))) := by
          gcongr; exact prob_le_one
      _ = ENNReal.ofReal (Real.exp (-(2 * a * T))) := one_mul _
  have hmeas : (circuitLaw n T) {ω : Fin T → Gate n | (complexity (1 / 2) (circuitU ω) : ℝ≥0∞) ≤
      ENNReal.ofReal (a * T)} ≤
      ENNReal.ofReal (Real.exp (-(β * T))) + ENNReal.ofReal (Real.exp (-(2 * a * T))) := by
    calc (circuitLaw n T) {ω : Fin T → Gate n | (complexity (1 / 2) (circuitU ω) : ℝ≥0∞) ≤
          ENNReal.ofReal (a * T)}
        ≤ (circuitLaw n T) (φ ⁻¹' (B₁ ∪ B₂)) := measure_mono hsub
      _ ≤ (μe.prod μg) (B₁ ∪ B₂) := by rw [hcl]; exact hφ.measure_preimage_le _
      _ ≤ (μe.prod μg) B₁ + (μe.prod μg) B₂ := measure_union_le _ _
      _ ≤ _ := add_le_add hB1 hB2
  have hreal : (circuitLaw n T).real {ω : Fin T → Gate n |
      (complexity (1 / 2) (circuitU ω) : ℝ≥0∞) ≤ ENNReal.ofReal (a * T)} ≤
      Real.exp (-(β * T)) + Real.exp (-(2 * a * T)) := by
    have := ENNReal.toReal_mono (by finiteness) hmeas
    rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (by positivity)] at this
    exact this
  refine hreal.trans ?_
  have hTR1 : (1 : ℝ) ≤ T := by linarith
  have e1 : Real.exp (-(β * T)) = Real.exp (-(a * T)) * Real.exp (-(L * T)) := by
    rw [← Real.exp_add, hβ]; ring_nf
  have e2 : Real.exp (-(L * T)) ≤ Real.exp (-L) := Real.exp_le_exp.mpr (by nlinarith)
  have e3 : Real.exp (-(2 * a * T)) = Real.exp (-(a * T)) * Real.exp (-(a * T)) := by
    rw [← Real.exp_add]; ring_nf
  have e4 : Real.exp (-(a * T)) ≤ Real.exp (-a) := Real.exp_le_exp.mpr (by nlinarith)
  have hpos : 0 < Real.exp (-(a * T)) := Real.exp_pos _
  rw [e1, e3]
  calc Real.exp (-(a * T)) * Real.exp (-(L * T)) + Real.exp (-(a * T)) * Real.exp (-(a * T))
      ≤ Real.exp (-(a * T)) * Real.exp (-L) + Real.exp (-(a * T)) * Real.exp (-a) := by
        gcongr
    _ = Real.exp (-(a * T)) := by rw [hexpL, hδ]; ring

end OneGateComplexity

open OneGateComplexity

/-- Proposition 9 (arXiv:2609.17457v1, p. 20). There exist absolute constants `c₀, c, a > 0` such
that for all `n` and `2 ≤ T ≤ c₀n`, `P[C_{1/2}(U_T) ≤ cT] ≤ exp(−aT)`. -/
theorem solution :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ c : ℝ, 0 < c ∧ ∃ a : ℝ, 0 < a ∧ ∀ n T : ℕ, 2 ≤ T → (T : ℝ) ≤ c₀ * n →
      (circuitLaw n T).real
          {ω | (complexity (1 / 2) (circuitU ω) : ℝ≥0∞) ≤ ENNReal.ofReal (c * T)} ≤
        Real.exp (-(a * T)) := prop9_main
