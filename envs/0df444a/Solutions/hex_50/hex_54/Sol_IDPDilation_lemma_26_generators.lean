-- Prove2me | solution 1 for IDPDilation.lemma_26_generators
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:37:58.358256+00:00
-- url     : https://prove2.me/submissions/19a9f9f0-51cb-40f5-977c-a60e8f9cdbcb

import Mathlib

namespace IDPDilation.L26GAux

open Finset

set_option linter.unusedSectionVars false

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def Ker (A : Matrix (ι) (κ) ℤ) (v : κ → ℝ) : Prop :=
  ∀ i, ∑ j, (A i j : ℝ) * v j = 0

def Conf (x y : κ → ℝ) : Prop := ∀ j, x j ≠ 0 → 0 < x j * y j

noncomputable def supp (v : κ → ℝ) : Finset (κ) := univ.filter (fun j => v j ≠ 0)

def Uniq (A : Matrix (ι) (κ) ℤ) (v : κ → ℝ) : Prop :=
  ∀ x, Ker A x → (∀ j, v j = 0 → x j = 0) → ∃ α : ℝ, ∀ j, x j = α * v j

theorem conf_self (w : κ → ℝ) : Conf w w := fun _ h => mul_self_pos.mpr h

theorem conf_trans {x y z : κ → ℝ} (h1 : Conf x y) (h2 : Conf y z) : Conf x z := by
  intro j hx
  have a := h1 j hx
  have hy : y j ≠ 0 := by
    intro h; rw [h, mul_zero] at a; exact lt_irrefl _ a
  have b := h2 j hy
  by_contra hc
  push Not at hc
  have : (x j * z j) * (y j * y j) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc (mul_self_nonneg _)
  nlinarith [mul_pos a b]

theorem conf_smul {v w x : κ → ℝ} (h : Conf v w) {γ : ℝ} (hγ : 0 < γ)
    (hx : ∀ j, x j = γ * v j) : Conf x w := by
  intro j hj
  have hv : v j ≠ 0 := by intro h0; apply hj; rw [hx j, h0, mul_zero]
  rw [hx j, mul_assoc]
  exact mul_pos hγ (h j hv)

theorem ker_sub {A : Matrix (ι) (κ) ℤ} {v z : κ → ℝ} (hv : Ker A v) (hz : Ker A z)
    (t : ℝ) : Ker A (fun j => v j - t * z j) := by
  intro i
  have h1 := hv i
  have h2 := hz i
  simp only [mul_sub, Finset.sum_sub_distrib]
  have : ∑ j, (A i j : ℝ) * (t * z j) = t * ∑ j, (A i j : ℝ) * z j := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; ring
  rw [this, h1, h2]; ring

theorem reduce (v z : κ → ℝ) (hsub : ∀ j, z j ≠ 0 → v j ≠ 0) (hpos : ∃ j, 0 < z j * v j) :
    ∃ t : ℝ, 0 < t ∧ Conf (fun j => v j - t * z j) v ∧ ∃ j1, v j1 ≠ 0 ∧ v j1 - t * z j1 = 0 := by
  classical
  have hPne : (univ.filter (fun j => 0 < z j * v j)).Nonempty := by
    obtain ⟨j, hj⟩ := hpos; exact ⟨j, by simp [hj]⟩
  obtain ⟨j1, hj1P, hmin⟩ := (univ.filter (fun j => 0 < z j * v j)).exists_min_image
    (fun j => v j / z j) hPne
  have hj1 : 0 < z j1 * v j1 := (mem_filter.mp hj1P).2
  have hz1 : z j1 ≠ 0 := by intro h; rw [h, zero_mul] at hj1; exact lt_irrefl _ hj1
  have hv1 : v j1 ≠ 0 := by intro h; rw [h, mul_zero] at hj1; exact lt_irrefl _ hj1
  have htpos : 0 < v j1 / z j1 := by
    have : v j1 / z j1 = (z j1 * v j1) / (z j1 * z j1) := by field_simp
    rw [this]; exact div_pos hj1 (mul_self_pos.mpr hz1)
  refine ⟨v j1 / z j1, htpos, ?_, j1, hv1, ?_⟩
  · intro j hj
    by_cases hzj : z j = 0
    · simp only [hzj, mul_zero, sub_zero] at hj ⊢; exact mul_self_pos.mpr hj
    · have hvj := hsub j hzj
      rcases lt_or_ge 0 (z j * v j) with hp | hn
      · have hle : v j1 / z j1 ≤ v j / z j := hmin j (by simp [hp])
        have h0 : 0 ≤ (v j - v j1 / z j1 * z j) * v j := by
          have : (v j - v j1 / z j1 * z j) * v j = (z j * v j) * (v j / z j - v j1 / z j1) := by
            field_simp; try ring
          rw [this]; exact mul_nonneg hp.le (by linarith)
        rcases h0.lt_or_eq with h | h
        · exact h
        · exact absurd h.symm (mul_ne_zero hj hvj)
      · have hn' : z j * v j < 0 := lt_of_le_of_ne hn (mul_ne_zero hzj hvj)
        have : (v j - v j1 / z j1 * z j) * v j = v j * v j - v j1 / z j1 * (z j * v j) := by ring
        rw [this]
        nlinarith [mul_self_pos.mpr hvj, mul_pos htpos (neg_pos.mpr hn')]
  · rw [div_mul_cancel₀ _ hz1, sub_self]

theorem card_lt {v' v : κ → ℝ} (hc : Conf v' v) (j1 : κ) (h1 : v j1 ≠ 0) (h2 : v' j1 = 0) :
    (supp v').card < (supp v).card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨j1, by simp [supp, h1], by simp [supp, h2]⟩
  · intro j hj
    simp only [supp, mem_filter, mem_univ, true_and] at hj ⊢
    have := hc j hj
    intro h; rw [h, mul_zero] at this; exact lt_irrefl _ this

theorem circuit (A : Matrix (ι) (κ) ℤ) (w : κ → ℝ) (hw : Ker A w)
    (hw0 : ∃ j, w j ≠ 0) :
    ∃ v, Ker A v ∧ (∃ j, v j ≠ 0) ∧ Conf v w ∧ Uniq A v := by
  classical
  have hex : ∃ n, ∃ v, Ker A v ∧ (∃ j, v j ≠ 0) ∧ Conf v w ∧ (supp v).card = n :=
    ⟨_, w, hw, hw0, conf_self w, rfl⟩
  obtain ⟨v, hv, hv0, hvc, hvn⟩ := Nat.find_spec hex
  refine ⟨v, hv, hv0, hvc, ?_⟩
  intro x hx hxs
  obtain ⟨j0, hj0⟩ := hv0
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = x j0 / v j0 := ⟨_, rfl⟩
  by_cases hz : ∀ j, x j - β * v j = 0
  · exact ⟨β, fun j => by have := hz j; linarith⟩
  · exfalso
    push Not at hz
    obtain ⟨j, hj⟩ := hz
    have hzsub : ∀ j, x j - β * v j ≠ 0 → v j ≠ 0 := by
      intro j hj hvj; apply hj; rw [hxs j hvj, hvj]; ring
    have hvj := hzsub j hj
    have hzj0 : x j0 - β * v j0 = 0 := by rw [hβ, div_mul_cancel₀ _ hj0, sub_self]
    have hzker : Ker A (fun j => x j - β * v j) := ker_sub hx hv β
    obtain ⟨z', hz'ker, hz'sub, hz'pos, hz'j0⟩ : ∃ z' : κ → ℝ, Ker A z' ∧
        (∀ j, z' j ≠ 0 → v j ≠ 0) ∧ (∃ j, 0 < z' j * v j) ∧ z' j0 = 0 := by
      rcases lt_or_gt_of_ne (mul_ne_zero hj hvj) with h | h
      · refine ⟨fun j => 0 - 1 * (x j - β * v j), ?_, ?_, ⟨j, by show 0 < (0 - 1 * (x j - β * v j)) * v j; nlinarith⟩, ?_⟩
        · have := ker_sub (A := A) (v := fun _ => 0) (fun i => by simp) hzker 1
          exact this
        · intro j' hj'; apply hzsub j'; intro h'; apply hj'; simp only; rw [h']; ring
        · simp only; rw [hzj0]; ring
      · exact ⟨_, hzker, hzsub, ⟨j, h⟩, hzj0⟩
    obtain ⟨t, _, hconf, j1, hj1, hj1'⟩ := reduce v z' hz'sub hz'pos
    have hlt := card_lt hconf j1 hj1 hj1'
    have hmin := Nat.find_min hex (by rw [← hvn]; exact hlt)
    apply hmin
    refine ⟨_, ker_sub hv hz'ker t, ⟨j0, ?_⟩, conf_trans hconf hvc, rfl⟩
    show v j0 - t * z' j0 ≠ 0; rw [hz'j0, mul_zero, sub_zero]; exact hj0

theorem decomp_real (A : Matrix ι κ ℤ) : ∀ n, ∀ w : κ → ℝ, Ker A w → (supp w).card = n →
    ∃ (k : ℕ) (μ : Fin k → ℝ) (g : Fin k → κ → ℝ), (∀ l, 0 ≤ μ l) ∧
      (∀ l, Ker A (g l) ∧ (∃ j, g l j ≠ 0) ∧ Conf (g l) w ∧ Uniq A (g l)) ∧
      ∀ j, w j = ∑ l, μ l * g l j := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro w hw hn
  by_cases hw0 : ∃ j, w j ≠ 0
  · obtain ⟨v, hv, hv0, hvc, hU⟩ := circuit A w hw hw0
    obtain ⟨j, hj⟩ := hv0
    obtain ⟨t, ht, hconf, j1, hj1, hj1'⟩ := reduce w v
      (fun j hj => by
        have := hvc j hj; intro h; rw [h, mul_zero] at this; exact lt_irrefl _ this)
      ⟨j, by have := hvc j hj; linarith [mul_comm (v j) (w j)]⟩
    have hlt := card_lt hconf j1 hj1 hj1'
    obtain ⟨k, μ, g, hμ0, hg, hμ⟩ := ih _ (hn ▸ hlt) _ (ker_sub hw hv t) rfl
    refine ⟨k + 1, Fin.cons t μ, Fin.cons v g, ?_, ?_, ?_⟩
    · intro l; refine Fin.cases ?_ (fun l => ?_) l
      · simpa using ht.le
      · simpa using hμ0 l
    · intro l; refine Fin.cases ?_ (fun l => ?_) l
      · simpa using ⟨hv, ⟨j, hj⟩, hvc, hU⟩
      · obtain ⟨a, b, c, e⟩ := hg l
        simpa using ⟨a, b, conf_trans c hconf, e⟩
    · intro j'
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [← hμ j']; ring
  · push Not at hw0
    exact ⟨0, Fin.elim0, Fin.elim0, fun l => l.elim0, fun l => l.elim0,
      fun j => by simp [hw0 j]⟩

end IDPDilation.L26GAux

namespace IDPDilation.L26GAux

open Finset

theorem dot_zero_of_mem_span {m : ℕ} (z : Fin m → ℝ) (s : Set (Fin m → ℝ))
    (hs : ∀ u ∈ s, ∑ j, u j * z j = 0) (u : Fin m → ℝ) (hu : u ∈ Submodule.span ℝ s) :
    ∑ j, u j * z j = 0 := by
  induction hu using Submodule.span_induction with
  | mem x hx => exact hs x hx
  | zero => simp
  | add x y _ _ hx hy => simp [add_mul, Finset.sum_add_distrib, hx, hy]
  | smul a x _ hx => simp [mul_assoc, ← Finset.mul_sum, hx]

theorem core {n : ℕ} {τ : Type*} [Fintype τ] (ρ : τ → Fin (n+1) → ℤ) (M : ℤ)
    (hρ : ∀ t j, |ρ t j| ≤ M) (r : Fin (n+1) → ℝ) (hr0 : r ≠ 0)
    (hr : ∀ t, ∑ j, (ρ t j : ℝ) * r j = 0)
    (h : ∀ z : Fin (n+1) → ℝ, (∀ t, ∑ j, (ρ t j : ℝ) * z j = 0) → ∃ α : ℝ, ∀ j, z j = α * r j) :
    ∃ c : Fin (n+1) → ℤ, (∀ j, |c j| ≤ (n.factorial : ℤ) * M ^ n) ∧
      ∃ α : ℝ, α ≠ 0 ∧ ∀ j, (c j : ℝ) = α * r j := by
  classical
  let ρ' : τ → Fin (n+1) → ℝ := fun t j => (ρ t j : ℝ)
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' ℝ ρ'
  haveI : Finite κ := Finite.of_injective a ha
  letI : Fintype κ := Fintype.ofFinite κ
  -- orthogonality to the chosen rows implies orthogonality to all rows
  have hperp : ∀ z : Fin (n+1) → ℝ, (∀ i, ∑ j, ρ' (a i) j * z j = 0) →
      ∀ t, ∑ j, ρ' t j * z j = 0 := by
    intro z hz t
    apply dot_zero_of_mem_span z (Set.range (ρ' ∘ a))
    · rintro u ⟨i, rfl⟩; exact hz i
    · rw [hspan]; exact Submodule.subset_span ⟨t, rfl⟩
  -- dimension count
  let B : Matrix κ (Fin (n+1)) ℝ := Matrix.of (ρ' ∘ a)
  have hker : LinearMap.ker B.mulVecLin = ℝ ∙ r := by
    ext z
    rw [LinearMap.mem_ker, Submodule.mem_span_singleton, Matrix.mulVecLin_apply]
    constructor
    · intro hz
      have h1 : ∀ i, ∑ j, ρ' (a i) j * z j = 0 := by
        intro i; have := congrFun hz i
        simpa [B, Matrix.mulVec, dotProduct] using this
      obtain ⟨α, hα⟩ := h z (hperp z h1)
      exact ⟨α, funext fun j => by simp [hα j]⟩
    · rintro ⟨α, rfl⟩
      funext i
      have := hr (a i)
      simp only [Matrix.mulVec, dotProduct, B, Matrix.of_apply, Function.comp, Pi.smul_apply,
        smul_eq_mul, Pi.zero_apply, ρ']
      rw [show ∑ j, (ρ (a i) j : ℝ) * (α * r j) = α * ∑ j, (ρ (a i) j : ℝ) * r j by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring, this, mul_zero]
  have hrank : B.rank = Fintype.card κ := by
    rw [Matrix.rank_eq_finrank_span_row]
    exact finrank_span_eq_card hli
  have hcard : Fintype.card κ = n := by
    have h1 := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
    rw [hker, finrank_span_singleton hr0, Module.finrank_fin_fun] at h1
    have h2 : Module.finrank ℝ (LinearMap.range B.mulVecLin) = B.rank := rfl
    omega
  let e : κ ≃ Fin n := Fintype.equivFinOfCardEq hcard
  let b : Fin n → Fin (n+1) → ℤ := fun i => ρ (a (e.symm i))
  let N : (Fin (n+1) → ℤ) → Matrix (Fin (n+1)) (Fin (n+1)) ℤ := fun v => Matrix.of (Fin.cons v b)
  let c : Fin (n+1) → ℤ := fun j => (-1) ^ (j : ℕ) * (Matrix.of fun i k => b i (j.succAbove k)).det
  have hdet : ∀ v, (N v).det = ∑ j, v j * c j := by
    intro v
    rw [Matrix.det_succ_row_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : (N v).submatrix Fin.succ j.succAbove = Matrix.of fun i k => b i (j.succAbove k) := by
      ext i k; simp [N]
    rw [this]; simp only [N, c, Matrix.of_apply, Fin.cons_zero]; ring
  have hkerc : ∀ i, ∑ j, b i j * c j = 0 := by
    intro i
    rw [← hdet]
    exact Matrix.det_zero_of_row_eq (i := 0) (j := i.succ) (Fin.succ_ne_zero i).symm
      (by funext k; simp [N])
  have hbound : ∀ j, |c j| ≤ (n.factorial : ℤ) * M ^ n := by
    intro j
    have := Matrix.det_le (abv := AbsoluteValue.abs)
      (A := (Matrix.of fun i k => b i (j.succAbove k))) (x := M) (fun i k => hρ _ _)
    simp only [Fintype.card_fin, nsmul_eq_mul, AbsoluteValue.abs_apply] at this
    simp only [c, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact_mod_cast this
  -- real version
  let c' : Fin (n+1) → ℝ := fun j => (c j : ℝ)
  have hc'perp : ∀ t, ∑ j, ρ' t j * c' j = 0 := by
    apply hperp
    intro i
    have := hkerc (e i)
    simp only [b, Equiv.symm_apply_apply] at this
    simp only [ρ', c']
    exact_mod_cast this
  obtain ⟨α, hα⟩ := h c' hc'perp
  -- c ≠ 0
  let b' : Fin n → Fin (n+1) → ℝ := fun i k => (b i k : ℝ)
  have hli' : LinearIndependent ℝ b' := hli.comp e.symm e.symm.injective
  obtain ⟨j0, hj0⟩ : ∃ j, (Pi.single j (1 : ℝ) : Fin (n+1) → ℝ) ∉ Submodule.span ℝ (Set.range b') := by
    by_contra hall
    push Not at hall
    have htop : Submodule.span ℝ (Set.range b') = ⊤ := by
      rw [eq_top_iff, ← (Pi.basisFun ℝ (Fin (n+1))).span_eq, Submodule.span_le]
      rintro u ⟨j, rfl⟩
      simpa using hall j
    have h1 := finrank_span_eq_card hli'
    rw [htop, finrank_top, Module.finrank_fin_fun, Fintype.card_fin] at h1
    omega
  have hcj0 : c j0 ≠ 0 := by
    have hli2 : LinearIndependent ℝ (Fin.cons (Pi.single j0 (1 : ℝ)) b') :=
      linearIndependent_finCons.mpr ⟨hli', hj0⟩
    let v0 : Fin (n+1) → ℤ := Pi.single j0 1
    have hmat : (Int.castRingHom ℝ).mapMatrix (N v0) =
        Matrix.of (Fin.cons (Pi.single j0 (1 : ℝ)) b') := by
      ext i k
      refine Fin.cases ?_ (fun i => ?_) i
      · simp only [RingHom.mapMatrix_apply, Matrix.map_apply, N, Matrix.of_apply, Fin.cons_zero, v0]
        by_cases hk : k = j0
        · subst hk; simp
        · simp [Pi.single_apply, hk]
      · simp [N, b']
    have hunit : IsUnit (Matrix.of (Fin.cons (Pi.single j0 (1 : ℝ)) b')) :=
      Matrix.linearIndependent_rows_iff_isUnit.mp hli2
    have hdet0 := (Matrix.isUnit_iff_isUnit_det _).mp hunit
    rw [← hmat, ← RingHom.map_det] at hdet0
    have hd : (N v0).det = c j0 := by
      rw [hdet]; simp [v0, Pi.single_apply]
    rw [hd] at hdet0
    intro h0; rw [h0] at hdet0; simp at hdet0
  refine ⟨c, hbound, α, ?_, hα⟩
  rintro rfl
  have := hα j0
  simp only [zero_mul, c'] at this
  exact hcj0 (by exact_mod_cast this)

end IDPDilation.L26GAux

namespace IDPDilation.L26GAux

open Finset

section
variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

def ext (A : Matrix ι (Fin (n+1)) ℤ) : Matrix ι (Fin (n+1) ⊕ ι) ℤ :=
  fun k => Sum.elim (A k) (fun k' => if k = k' then -1 else 0)

theorem ker_ext_iff (A : Matrix ι (Fin (n+1)) ℤ) (v : Fin (n+1) ⊕ ι → ℝ) :
    Ker (ext A) v ↔ ∀ k, ∑ j, (A k j : ℝ) * v (Sum.inl j) = v (Sum.inr k) := by
  unfold Ker
  refine forall_congr' fun k => ?_
  rw [Fintype.sum_sum_type]
  simp only [ext, Sum.elim_inl, Sum.elim_inr]
  have : ∑ k', (((if k = k' then -1 else 0 : ℤ)) : ℝ) * v (Sum.inr k') = - v (Sum.inr k) := by
    simp [apply_ite (Int.cast : ℤ → ℝ), ite_mul]
  rw [this]
  constructor <;> intro h <;> linarith

theorem per_circuit (A : Matrix ι (Fin (n+1)) ℤ) (M : ℤ) (hM : 1 ≤ M) (hA : ∀ k j, |A k j| ≤ M)
    (w g : Fin (n+1) ⊕ ι → ℝ) (hw : ∀ k, 0 ≤ w (Sum.inr k))
    (hg : Ker (ext A) g ∧ (∃ j, g j ≠ 0) ∧ Conf g w ∧ Uniq (ext A) g) :
    ∃ P : Fin (n+1) → ℤ, (∀ j, |P j| ≤ (n.factorial : ℤ) * M ^ n) ∧
      (∀ k, 0 ≤ ∑ j, A k j * P j) ∧ ∃ β : ℝ, 0 ≤ β ∧ ∀ j, g (Sum.inl j) = β * P j := by
  classical
  obtain ⟨hgk, ⟨i0, hi0⟩, hgc, hgu⟩ := hg
  rw [ker_ext_iff] at hgk
  let r : Fin (n+1) → ℝ := fun j => g (Sum.inl j)
  let ρ : (Fin (n+1) ⊕ ι) → Fin (n+1) → ℤ :=
    Sum.elim (fun j => if g (Sum.inl j) = 0 then Pi.single j 1 else 0)
      (fun k => if g (Sum.inr k) = 0 then A k else 0)
  have hρ : ∀ t j, |ρ t j| ≤ M := by
    intro t j
    rcases t with j' | k
    · simp only [ρ, Sum.elim_inl]
      split_ifs
      · by_cases hj : j = j'
        · subst hj; simpa using hM
        · simp [hj]; omega
      · simp; omega
    · simp only [ρ, Sum.elim_inr]
      split_ifs
      · exact hA k j
      · simp; omega
  have hsingle : ∀ (j : Fin (n+1)) (z : Fin (n+1) → ℝ),
      ∑ j', (((Pi.single j (1 : ℤ) : Fin (n+1) → ℤ) j' : ℤ) : ℝ) * z j' = z j := by
    intro j z
    simp [Pi.single_apply, apply_ite (Int.cast : ℤ → ℝ), ite_mul]
  have hr0 : r ≠ 0 := by
    intro h0
    apply hi0
    rcases i0 with j | k
    · exact congrFun h0 j
    · rw [← hgk k]; simp [show ∀ j, g (Sum.inl j) = 0 from fun j => congrFun h0 j]
  have hr : ∀ t, ∑ j, (ρ t j : ℝ) * r j = 0 := by
    intro t
    rcases t with j' | k
    · simp only [ρ, Sum.elim_inl]
      split_ifs with h
      · rw [hsingle]; exact h
      · simp
    · simp only [ρ, Sum.elim_inr]
      split_ifs with h
      · rw [hgk k]; exact h
      · simp
  have hU : ∀ z : Fin (n+1) → ℝ, (∀ t, ∑ j, (ρ t j : ℝ) * z j = 0) →
      ∃ α : ℝ, ∀ j, z j = α * r j := by
    intro z hz
    let wz : Fin (n+1) ⊕ ι → ℝ := Sum.elim z (fun k => ∑ j, (A k j : ℝ) * z j)
    have hker : Ker (ext A) wz := by
      rw [ker_ext_iff]; intro k; simp [wz]
    obtain ⟨α, hα⟩ := hgu wz hker (by
      intro i hi
      rcases i with j | k
      · have := hz (Sum.inl j)
        simp only [ρ, Sum.elim_inl, hi, if_true] at this
        rw [hsingle] at this
        simpa [wz] using this
      · have := hz (Sum.inr k)
        simp only [ρ, Sum.elim_inr, hi, if_true] at this
        simpa [wz] using this)
    exact ⟨α, fun j => by simpa [wz, r] using hα (Sum.inl j)⟩
  obtain ⟨c, hcb, α, hα0, hcα⟩ := core ρ M hρ r hr0 hr hU
  let P : Fin (n+1) → ℤ := if 0 < α then c else -c
  have hP : ∀ j, (P j : ℝ) = |α| * r j := by
    intro j
    by_cases hpos : 0 < α
    · simp [P, hpos, abs_of_pos hpos, hcα j]
    · have hneg : α < 0 := lt_of_le_of_ne (not_lt.mp hpos) hα0
      simp [P, hpos, abs_of_neg hneg, hcα j]
  have hαpos : 0 < |α| := abs_pos.mpr hα0
  refine ⟨P, fun j => ?_, fun k => ?_, |α|⁻¹, inv_nonneg.mpr hαpos.le, fun j => ?_⟩
  · by_cases hpos : 0 < α
    · simp only [P, hpos, if_true]; exact hcb j
    · simp only [P, hpos, if_false, Pi.neg_apply, abs_neg]; exact hcb j
  · have hgk0 : 0 ≤ g (Sum.inr k) := by
      by_contra hlt
      push Not at hlt
      have := hgc (Sum.inr k) hlt.ne
      nlinarith [hw k]
    have : (0 : ℝ) ≤ ∑ j, (A k j : ℝ) * (P j : ℝ) := by
      simp_rw [hP]
      rw [show ∑ j, (A k j : ℝ) * (|α| * r j) = |α| * ∑ j, (A k j : ℝ) * r j by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring]
      rw [hgk k]
      exact mul_nonneg hαpos.le hgk0
    exact_mod_cast this
  · rw [hP j]; field_simp; rfl

theorem gen_thm (A : Matrix ι (Fin (n+1)) ℤ) (M : ℤ) (hM : 1 ≤ M) (hA : ∀ k j, |A k j| ≤ M)
    (x : Fin (n+1) → ℝ) (hx : ∀ k, 0 ≤ ∑ j, (A k j : ℝ) * x j) :
    ∃ (m : ℕ) (c : Fin m → ℝ) (P : Fin m → Fin (n+1) → ℤ), (∀ l, 0 ≤ c l) ∧
      (∀ l j, |P l j| ≤ (n.factorial : ℤ) * M ^ n) ∧ (∀ l k, 0 ≤ ∑ j, A k j * P l j) ∧
      ∀ j, x j = ∑ l, c l * (P l j : ℝ) := by
  classical
  let w : Fin (n+1) ⊕ ι → ℝ := Sum.elim x (fun k => ∑ j, (A k j : ℝ) * x j)
  have hw : Ker (ext A) w := by rw [ker_ext_iff]; intro k; simp [w]
  obtain ⟨m, μ, g, hμ0, hg, hμ⟩ := decomp_real (ext A) _ w hw rfl
  have hpc := fun l => per_circuit A M hM hA w (g l) (fun k => by simpa [w] using hx k) (hg l)
  choose P hPb hPk β hβ0 hβ using hpc
  refine ⟨m, fun l => μ l * β l, P, fun l => mul_nonneg (hμ0 l) (hβ0 l), hPb, hPk, fun j => ?_⟩
  have := hμ (Sum.inl j)
  simp only [w, Sum.elim_inl] at this
  rw [this]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [hβ l j]; ring

end

end IDPDilation.L26GAux

namespace IDPDilation.L26GAux

open Finset Matrix

theorem phi_bound (n Δ : ℕ) (hΔ : 1 ≤ Δ) :
    n.factorial * (n.factorial * Δ ^ n) ^ n ≤ ((n + 1) * Δ) ^ ((n + 1) ^ 2) := by
  have h1 : n.factorial ≤ (n + 1) ^ n :=
    (Nat.factorial_le_pow n).trans (Nat.pow_le_pow_left (by omega) n)
  calc n.factorial * (n.factorial * Δ ^ n) ^ n
      ≤ (n + 1) ^ n * ((n + 1) ^ n * Δ ^ n) ^ n :=
        Nat.mul_le_mul h1 (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ h1) n)
    _ = (n + 1) ^ (n + n * n) * Δ ^ (n * n) := by
        rw [mul_pow, ← pow_mul, ← pow_mul, pow_add]; ring
    _ ≤ (n + 1) ^ ((n + 1) ^ 2) * Δ ^ ((n + 1) ^ 2) :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by nlinarith))
          (Nat.pow_le_pow_right hΔ (by nlinarith))
    _ = ((n + 1) * Δ) ^ ((n + 1) ^ 2) := by rw [mul_pow]

theorem adj_bound {n Δ : ℕ} (U : Matrix (Fin (n+1)) (Fin (n+1)) ℤ) (hU : ∀ i j, |U i j| ≤ (Δ : ℤ))
    (i j : Fin (n+1)) : |U.adjugate i j| ≤ ((n.factorial * Δ ^ n : ℕ) : ℤ) := by
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
    one_mul]
  have := Matrix.det_le (abv := AbsoluteValue.abs) (A := U.submatrix j.succAbove i.succAbove)
    (x := (Δ : ℤ)) (fun a b => hU _ _)
  simpa [Fintype.card_fin, nsmul_eq_mul] using this

theorem sign_mul_self_nonneg (D : ℤ) : (0 : ℝ) ≤ (D.sign : ℝ) * (D : ℝ) := by
  rcases lt_trichotomy D 0 with h | h | h
  · rw [Int.sign_eq_neg_one_of_neg h]
    have : (D : ℝ) < 0 := by exact_mod_cast h
    push_cast; linarith
  · simp [h]
  · rw [Int.sign_eq_one_of_pos h]
    have : (0 : ℝ) < D := by exact_mod_cast h
    push_cast; linarith

theorem cone_to_ineq {d : ℕ} (U : Matrix (Fin d) (Fin d) ℤ) (x lam : Fin d → ℝ)
    (h0 : ∀ j, 0 ≤ lam j) (hx : ∀ i, ∑ j, (U i j : ℝ) * lam j = x i) (i : Fin d) :
    0 ≤ ∑ j, (((U.det.sign * U.adjugate i j : ℤ)) : ℝ) * x j := by
  let Ur : Matrix (Fin d) (Fin d) ℝ := (Int.castRingHom ℝ).mapMatrix U
  have hxv : x = Ur *ᵥ lam := by
    funext i; rw [← hx i]; rfl
  have hadj : ∀ a b, (U.adjugate a b : ℝ) = Ur.adjugate a b := by
    intro a b
    rw [← RingHom.map_adjugate]; rfl
  have hdet : (U.det : ℝ) = Ur.det := RingHom.map_det (Int.castRingHom ℝ) U
  have hkey : Ur.adjugate *ᵥ x = Ur.det • lam := by
    rw [hxv, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hi := congrFun hkey i
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hi
  have : ∑ j, (((U.det.sign * U.adjugate i j : ℤ)) : ℝ) * x j =
      (U.det.sign : ℝ) * ∑ j, Ur.adjugate i j * x j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast; rw [hadj]; ring
  rw [this, hi, ← hdet, ← mul_assoc]
  exact mul_nonneg (sign_mul_self_nonneg _) (h0 i)

theorem ineq_to_cone {d : ℕ} (U : Matrix (Fin d) (Fin d) ℤ) (hU : U.det ≠ 0) (P : Fin d → ℤ)
    (hP : ∀ i, 0 ≤ ∑ j, U.det.sign * U.adjugate i j * P j) :
    ∃ lam : Fin d → ℝ, (∀ j, 0 ≤ lam j) ∧ ∀ i, ∑ j, (U i j : ℝ) * lam j = (P i : ℝ) := by
  let s : Fin d → ℤ := U.adjugate *ᵥ P
  have hs : U *ᵥ s = U.det • P := by
    simp only [s]
    rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hDr : (U.det : ℝ) ≠ 0 := by exact_mod_cast hU
  refine ⟨fun j => (s j : ℝ) / U.det, fun j => ?_, fun i => ?_⟩
  · have h1 : 0 ≤ U.det.sign * s j := by
      have := hP j
      simp only [s, Matrix.mulVec, dotProduct, Finset.mul_sum]
      simpa [mul_assoc] using this
    rcases lt_or_gt_of_ne hU with h | h
    · rw [Int.sign_eq_neg_one_of_neg h] at h1
      have h2 : (s j : ℝ) ≤ 0 := by exact_mod_cast (by linarith : s j ≤ 0)
      have h3 : (U.det : ℝ) < 0 := by exact_mod_cast h
      exact div_nonneg_of_nonpos h2 h3.le
    · rw [Int.sign_eq_one_of_pos h] at h1
      have h2 : (0 : ℝ) ≤ s j := by exact_mod_cast (by linarith : 0 ≤ s j)
      have h3 : (0 : ℝ) < U.det := by exact_mod_cast h
      exact div_nonneg h2 h3.le
  · have hi := congrFun hs i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hi
    have hi' : ∑ j, (U i j : ℝ) * (s j : ℝ) = (U.det : ℝ) * P i := by
      have : ((∑ j, U i j * s j : ℤ) : ℝ) = ((U.det * P i : ℤ) : ℝ) := by
        rw [← hi]
      simp only [Int.cast_sum, Int.cast_mul] at this; exact this
    rw [show ∑ j, (U i j : ℝ) * ((s j : ℝ) / U.det) = (∑ j, (U i j : ℝ) * (s j : ℝ)) / U.det by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ => by ring, hi']
    field_simp

end IDPDilation.L26GAux

open IDPDilation.L26GAux in
theorem solution (d Δ : ℕ) : ∃ Φ : ℕ, Φ ≤ (d * Δ) ^ (d ^ 2) ∧
    ∀ 𝒰 : Finset (Matrix (Fin d) (Fin d) ℤ), 𝒰.Nonempty →
      (∀ U ∈ 𝒰, (∀ i j, |U i j| ≤ (Δ : ℤ)) ∧ U.det ≠ 0) →
      ∀ x : Fin d → ℝ,
        (∀ U ∈ 𝒰, ∃ lam : Fin d → ℝ, (∀ j, 0 ≤ lam j) ∧ ∀ i, ∑ j, (U i j : ℝ) * lam j = x i) →
        ∃ (k : ℕ) (c : Fin k → ℝ) (P : Fin k → Fin d → ℤ),
          (∀ l, 0 ≤ c l) ∧
          (∀ l j, |P l j| ≤ (Φ : ℤ)) ∧
          (∀ l, ∀ U ∈ 𝒰, ∃ lam : Fin d → ℝ, (∀ j, 0 ≤ lam j) ∧
            ∀ i, ∑ j, (U i j : ℝ) * lam j = (P l i : ℝ)) ∧
          ∀ i, x i = ∑ l, c l * (P l i : ℝ) := by
  classical
  cases d with
  | zero =>
    refine ⟨0, by simp, fun 𝒰 _ _ x _ => ⟨0, Fin.elim0, Fin.elim0, fun l => l.elim0,
      fun l => l.elim0, fun l => l.elim0, fun i => i.elim0⟩⟩
  | succ n =>
    by_cases hΔ : Δ = 0
    · refine ⟨0, by simp, ?_⟩
      intro 𝒰 hne hU
      exfalso
      obtain ⟨U, hU𝒰⟩ := hne
      obtain ⟨hb, hdet⟩ := hU U hU𝒰
      apply hdet
      have : U = 0 := by
        ext i j
        have := hb i j
        rw [hΔ] at this
        simpa using this
      rw [this]; exact Matrix.det_zero
    · refine ⟨n.factorial * (n.factorial * Δ ^ n) ^ n, phi_bound n Δ (by omega), ?_⟩
      intro 𝒰 _ hU x hx
      let A : Matrix (↥𝒰 × Fin (n+1)) (Fin (n+1)) ℤ :=
        fun k j => k.1.1.det.sign * k.1.1.adjugate k.2 j
      let M : ℤ := ((n.factorial * Δ ^ n : ℕ) : ℤ)
      have hM : 1 ≤ M := by
        have : 1 ≤ n.factorial * Δ ^ n :=
          Nat.mul_le_mul (Nat.factorial_pos n) (Nat.one_le_pow _ _ (by omega))
        simp only [M]; exact_mod_cast this
      have hA : ∀ k j, |A k j| ≤ M := by
        intro k j
        simp only [A, abs_mul]
        have h1 : |k.1.1.det.sign| ≤ 1 := by
          rcases Int.sign_trichotomy k.1.1.det with h | h | h <;> rw [h] <;> simp
        have h2 := adj_bound k.1.1 (hU k.1.1 k.1.2).1 k.2 j
        calc |k.1.1.det.sign| * |k.1.1.adjugate k.2 j| ≤ 1 * M :=
              mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
          _ = M := one_mul _
      have hxA : ∀ k, 0 ≤ ∑ j, (A k j : ℝ) * x j := by
        intro k
        obtain ⟨lam, h0, hl⟩ := hx k.1.1 k.1.2
        exact cone_to_ineq k.1.1 x lam h0 hl k.2
      obtain ⟨m, c, P, hc0, hPb, hPk, hxP⟩ := gen_thm A M hM hA x hxA
      refine ⟨m, c, P, hc0, fun l j => ?_, fun l U hU𝒰 => ?_, hxP⟩
      · have := hPb l j
        simp only [M] at this
        push_cast at this ⊢
        exact this
      · exact ineq_to_cone U (hU U hU𝒰).2 (P l) (fun i => hPk l (⟨U, hU𝒰⟩, i))
