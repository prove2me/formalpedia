-- Prove2me | solution 1 for GraphAlignment.Possible.proposition_4_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T22:30:27.752169+00:00
-- url     : https://prove2.me/submissions/5f0e9e05-7e76-49a1-8461-c19a97e28e4a

import Mathlib
import Definitions.hex_26.hex_1a.Def_GraphAlignment_Possible_Setting
import Theorems.hex_76.hex_9a.Thm_GraphAlignment_Possible_lemma_B_1

namespace GraphAlignment.Possible
namespace P44

open Finset

section Contraction

variable {ι X : Type*} [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X]

lemma sum_eq_of_fiber (e : ι) (G1 G2 : (ι → X) → ℝ)
    (h : ∀ ω : ι → X, ∑ x, G1 (Function.update ω e x) = ∑ x, G2 (Function.update ω e x)) :
    ∑ ω, G1 ω = ∑ ω, G2 ω := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x0⟩⟩
  · have : IsEmpty (ι → X) := by
      rw [isEmpty_fun]; exact ⟨⟨e⟩, hX⟩
    simp
  set J := (Equiv.funSplitAt e X).symm
  have hJ : ∀ (y : X) (ω' : {j // j ≠ e} → X), J (y, ω') = Function.update (J (x0, ω')) e y := by
    intro y ω'
    funext j
    by_cases hj : j = e
    · subst hj; simp [J, Equiv.funSplitAt_symm_apply]
    · rw [Function.update_of_ne hj]; simp [J, Equiv.funSplitAt_symm_apply, hj]
  have hsplit : ∀ G : (ι → X) → ℝ, ∑ ω, G ω =
      ∑ ω' : {j // j ≠ e} → X, ∑ y, G (Function.update (J (x0, ω')) e y) := by
    intro G
    rw [← Fintype.sum_equiv J (fun yw => G (J yw)) G (fun _ => rfl), Fintype.sum_prod_type,
      Finset.sum_comm]
    apply Finset.sum_congr rfl; intro ω' _
    apply Finset.sum_congr rfl; intro y _
    rw [hJ]
  rw [hsplit G1, hsplit G2]
  apply Finset.sum_congr rfl; intro ω' _
  exact h _

/-- The contracted cycle sum. -/
noncomputable def Zf (π0 : X → ℝ) (M : Matrix X X ℝ) (S : Finset ι) (σ : Equiv.Perm ι)
    (m : ι → ℕ) : ℝ :=
  ∑ ω : ι → X, (∏ f ∈ Sᶜ, π0 (ω f)) * ∏ f ∈ S, (M ^ m f) (ω f) (ω (σ f))

lemma pow_nonneg_entries (M : Matrix X X ℝ) (hM : ∀ x y, 0 ≤ M x y) (k : ℕ) :
    ∀ x y, 0 ≤ (M ^ k) x y := by
  induction k with
  | zero => intro x y; simp [Matrix.one_apply]; split_ifs <;> norm_num
  | succ k ih =>
    intro x y
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun z _ => mul_nonneg (ih x z) (hM z y)

lemma Zf_nonneg (π0 : X → ℝ) (hπ0 : ∀ x, 0 ≤ π0 x) (M : Matrix X X ℝ) (hM : ∀ x y, 0 ≤ M x y)
    (S : Finset ι) (σ : Equiv.Perm ι) (m : ι → ℕ) : 0 ≤ Zf π0 M S σ m := by
  unfold Zf
  apply Finset.sum_nonneg; intro ω _
  apply mul_nonneg
  · exact Finset.prod_nonneg fun f _ => hπ0 _
  · exact Finset.prod_nonneg fun f _ => pow_nonneg_entries M hM _ _ _

lemma Zf_empty (π0 : X → ℝ) (hsum : ∑ x, π0 x = 1) (M : Matrix X X ℝ) (σ : Equiv.Perm ι)
    (m : ι → ℕ) : Zf π0 M ∅ σ m = 1 := by
  unfold Zf
  simp only [Finset.compl_empty, Finset.prod_empty, mul_one]
  rw [← Fintype.prod_sum (fun _ x => π0 x)]
  simp [hsum]

/-- removing a fixed point -/
lemma Zf_fixed (π0 : X → ℝ) (hsum : ∑ x, π0 x = 1) (M : Matrix X X ℝ) (S : Finset ι)
    (σ : Equiv.Perm ι) (m : ι → ℕ) (e : ι) (he : e ∈ S) (hσe : σ e = e) :
    Zf π0 M S σ m = (M ^ m e).trace * Zf π0 M (S.erase e) σ m := by
  unfold Zf
  rw [Finset.mul_sum]
  apply sum_eq_of_fiber e
  intro ω
  have hne : ∀ f ∈ S.erase e, f ≠ e ∧ σ f ≠ e := by
    intro f hf
    have hfe := Finset.ne_of_mem_erase hf
    refine ⟨hfe, fun h => hfe ?_⟩
    rw [← hσe] at h; exact σ.injective h
  have hP : ∀ x, ∏ f ∈ S.erase e, (M ^ m f) (Function.update ω e x f)
      (Function.update ω e x (σ f)) = ∏ f ∈ S.erase e, (M ^ m f) (ω f) (ω (σ f)) := by
    intro x
    apply Finset.prod_congr rfl; intro f hf
    rw [Function.update_of_ne (hne f hf).1, Function.update_of_ne (hne f hf).2]
  have hC : ∀ x, ∏ f ∈ Sᶜ, π0 (Function.update ω e x f) = ∏ f ∈ Sᶜ, π0 (ω f) := by
    intro x
    apply Finset.prod_congr rfl; intro f hf
    have : f ≠ e := by rintro rfl; exact (Finset.mem_compl.mp hf) he
    rw [Function.update_of_ne this]
  have hE : (S.erase e)ᶜ = insert e Sᶜ := Finset.compl_erase
  have heS : e ∉ Sᶜ := by simp [he]
  set C := ∏ f ∈ Sᶜ, π0 (ω f)
  set P := ∏ f ∈ S.erase e, (M ^ m f) (ω f) (ω (σ f))
  have hL : ∀ x, (∏ f ∈ Sᶜ, π0 (Function.update ω e x f)) *
      ∏ f ∈ S, (M ^ m f) (Function.update ω e x f) (Function.update ω e x (σ f)) =
      (M ^ m e) x x * (C * P) := by
    intro x
    rw [← Finset.mul_prod_erase S
      (fun f => (M ^ m f) (Function.update ω e x f) (Function.update ω e x (σ f))) he]
    simp only [hσe, Function.update_self]
    rw [hP, hC]; ring
  have hR : ∀ x, (M ^ m e).trace * ((∏ f ∈ (S.erase e)ᶜ, π0 (Function.update ω e x f)) *
      ∏ f ∈ S.erase e, (M ^ m f) (Function.update ω e x f) (Function.update ω e x (σ f))) =
      (M ^ m e).trace * (π0 x * (C * P)) := by
    intro x
    rw [hE, Finset.prod_insert heS, Function.update_self, hC, hP]; ring
  simp_rw [hL, hR]
  rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul, hsum, Matrix.trace]
  simp [Matrix.diag]

/-- contracting a non-fixed point `e` into its predecessor `d = σ⁻¹ e` -/
lemma Zf_contract (π0 : X → ℝ) (hsum : ∑ x, π0 x = 1) (M : Matrix X X ℝ) (S : Finset ι)
    (σ : Equiv.Perm ι) (m : ι → ℕ) (e : ι) (he : e ∈ S) (hσe : σ e ≠ e)
    (hd : σ.symm e ∈ S) :
    Zf π0 M S σ m = Zf π0 M (S.erase e) (σ * Equiv.swap (σ.symm e) e)
      (Function.update m (σ.symm e) (m (σ.symm e) + m e)) := by
  set d := σ.symm e with hddef
  have hde : d ≠ e := by
    intro h; apply hσe
    have : σ d = σ e := by rw [h]
    rw [← this, hddef]; simp
  have hσd : σ d = e := by simp [hddef]
  have hdS' : d ∈ S.erase e := Finset.mem_erase.mpr ⟨hde, hd⟩
  set σ' := σ * Equiv.swap d e
  set m' := Function.update m d (m d + m e)
  have hσ'd : σ' d = σ e := by simp [σ', Equiv.swap_apply_left]
  set R := (S.erase e).erase d
  have hR : ∀ f ∈ R, f ≠ e ∧ f ≠ d ∧ σ f ≠ e ∧ σ' f = σ f ∧ m' f = m f := by
    intro f hf
    have hfd := Finset.ne_of_mem_erase hf
    have hfe := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hf)
    refine ⟨hfe, hfd, ?_, ?_, ?_⟩
    · intro h; apply hfd; rw [← hσd] at h; exact σ.injective h
    · simp [σ', Equiv.swap_apply_of_ne_of_ne hfd hfe]
    · simp [m', Function.update_of_ne hfd]
  unfold Zf
  apply sum_eq_of_fiber e
  intro ω
  have hE : (S.erase e)ᶜ = insert e Sᶜ := Finset.compl_erase
  have heS : e ∉ Sᶜ := by simp [he]
  set C := ∏ f ∈ Sᶜ, π0 (ω f)
  set P := ∏ f ∈ R, (M ^ m f) (ω f) (ω (σ f))
  have hC : ∀ x, ∏ f ∈ Sᶜ, π0 (Function.update ω e x f) = C := by
    intro x
    apply Finset.prod_congr rfl; intro f hf
    have : f ≠ e := by rintro rfl; exact (Finset.mem_compl.mp hf) he
    rw [Function.update_of_ne this]
  have hL : ∀ x, (∏ f ∈ Sᶜ, π0 (Function.update ω e x f)) *
      ∏ f ∈ S, (M ^ m f) (Function.update ω e x f) (Function.update ω e x (σ f)) =
      (M ^ m d) (ω d) x * (M ^ m e) x (ω (σ e)) * (C * P) := by
    intro x
    rw [← Finset.mul_prod_erase S
      (fun f => (M ^ m f) (Function.update ω e x f) (Function.update ω e x (σ f))) he,
      ← Finset.mul_prod_erase (S.erase e)
      (fun f => (M ^ m f) (Function.update ω e x f) (Function.update ω e x (σ f))) hdS']
    simp only [Function.update_self, hσd, Function.update_of_ne hde,
      Function.update_of_ne hσe]
    have hP : ∏ f ∈ R, (M ^ m f) (Function.update ω e x f) (Function.update ω e x (σ f)) = P := by
      apply Finset.prod_congr rfl; intro f hf
      obtain ⟨h1, -, h3, -, -⟩ := hR f hf
      rw [Function.update_of_ne h1, Function.update_of_ne h3]
    rw [hP, hC]; ring
  have hRr : ∀ x, (∏ f ∈ (S.erase e)ᶜ, π0 (Function.update ω e x f)) *
      ∏ f ∈ S.erase e, (M ^ m' f) (Function.update ω e x f) (Function.update ω e x (σ' f)) =
      π0 x * (M ^ (m d + m e)) (ω d) (ω (σ e)) * (C * P) := by
    intro x
    rw [hE, Finset.prod_insert heS, Function.update_self, hC,
      ← Finset.mul_prod_erase (S.erase e)
      (fun f => (M ^ m' f) (Function.update ω e x f) (Function.update ω e x (σ' f))) hdS']
    simp only [hσ'd, Function.update_of_ne hde, Function.update_of_ne hσe]
    have hm'd : m' d = m d + m e := by simp [m']
    rw [hm'd]
    have hP : ∏ f ∈ R, (M ^ m' f) (Function.update ω e x f) (Function.update ω e x (σ' f)) = P := by
      apply Finset.prod_congr rfl; intro f hf
      obtain ⟨h1, -, h3, h4, h5⟩ := hR f hf
      rw [h4, h5, Function.update_of_ne h1, Function.update_of_ne h3]
    rw [hP]; ring
  simp_rw [hL, hRr]
  rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, hsum, one_mul, pow_add,
    Matrix.mul_apply]

theorem Zf_le (π0 : X → ℝ) (hπ0 : ∀ x, 0 ≤ π0 x) (hsum : ∑ x, π0 x = 1) (M : Matrix X X ℝ)
    (hM : ∀ x y, 0 ≤ M x y) (L : ℝ) (hL : 0 ≤ L) (htr : ∀ k : ℕ, 2 ≤ k → (M ^ k).trace ≤ L ^ k) :
    ∀ (N : ℕ) (S : Finset ι) (σ : Equiv.Perm ι) (m : ι → ℕ), S.card = N →
      (∀ f ∈ S, σ f ∈ S) → (∀ f ∈ S, 1 ≤ m f) → (∀ f ∈ S, σ f = f → 2 ≤ m f) →
      Zf π0 M S σ m ≤ L ^ (∑ f ∈ S, m f) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro S σ m hcard hσS hm1 hm2
  rcases S.eq_empty_or_nonempty with hS | ⟨e, he⟩
  · subst hS; rw [Zf_empty π0 hsum]; simp
  by_cases hσe : σ e = e
  · rw [Zf_fixed π0 hsum M S σ m e he hσe, ← Finset.add_sum_erase S m he, pow_add]
    have h1 : (M ^ m e).trace ≤ L ^ m e := htr _ (hm2 e he hσe)
    have hcard' : (S.erase e).card < N := by
      rw [Finset.card_erase_of_mem he, ← hcard]; exact Nat.sub_lt (Finset.card_pos.mpr ⟨e, he⟩) one_pos
    have h2 := ih _ hcard' (S.erase e) σ m rfl
      (by
        intro f hf
        have hfe := Finset.ne_of_mem_erase hf
        refine Finset.mem_erase.mpr ⟨?_, hσS f (Finset.mem_of_mem_erase hf)⟩
        intro h; apply hfe; rw [← hσe] at h; exact σ.injective h)
      (fun f hf => hm1 f (Finset.mem_of_mem_erase hf))
      (fun f hf => hm2 f (Finset.mem_of_mem_erase hf))
    exact mul_le_mul h1 h2 (Zf_nonneg π0 hπ0 M hM _ σ m) (pow_nonneg hL _)
  · -- predecessor
    have himg : S.image σ = S :=
      Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr hσS)
        (by rw [Finset.card_image_of_injective _ σ.injective])
    have hd : σ.symm e ∈ S := by
      have : e ∈ S.image σ := by rw [himg]; exact he
      obtain ⟨f, hf, hfe⟩ := Finset.mem_image.mp this
      rw [← hfe]; simpa using hf
    set d := σ.symm e with hddef
    have hσd : σ d = e := by simp [hddef]
    have hde : d ≠ e := by
      intro h; apply hσe
      have : σ d = σ e := by rw [h]
      rw [hσd] at this; exact this.symm
    rw [Zf_contract π0 hsum M S σ m e he hσe hd]
    have hdS' : d ∈ S.erase e := Finset.mem_erase.mpr ⟨hde, hd⟩
    set σ' := σ * Equiv.swap d e with hσ'
    set m' := Function.update m d (m d + m e) with hm'
    have hσ'd : σ' d = σ e := by simp [σ', Equiv.swap_apply_left]
    have hσ'f : ∀ f, f ≠ d → f ≠ e → σ' f = σ f := by
      intro f h1 h2; simp [σ', Equiv.swap_apply_of_ne_of_ne h1 h2]
    have hsum' : ∑ f ∈ S.erase e, m' f = ∑ f ∈ S, m f := by
      rw [← Finset.add_sum_erase (S.erase e) m' hdS', ← Finset.add_sum_erase S m he,
        ← Finset.add_sum_erase (S.erase e) m hdS']
      have : ∑ f ∈ (S.erase e).erase d, m' f = ∑ f ∈ (S.erase e).erase d, m f := by
        apply Finset.sum_congr rfl; intro f hf
        simp [m', Function.update_of_ne (Finset.ne_of_mem_erase hf)]
      rw [this]; simp [m']; ring
    rw [← hsum']
    have hcard' : (S.erase e).card < N := by
      rw [Finset.card_erase_of_mem he, ← hcard]; exact Nat.sub_lt (Finset.card_pos.mpr ⟨e, he⟩) one_pos
    apply ih _ hcard' (S.erase e) σ' m' rfl
    · intro f hf
      have hfe := Finset.ne_of_mem_erase hf
      have hfS := Finset.mem_of_mem_erase hf
      by_cases hfd : f = d
      · subst hfd; rw [hσ'd]; exact Finset.mem_erase.mpr ⟨hσe, hσS e he⟩
      · rw [hσ'f f hfd hfe]
        refine Finset.mem_erase.mpr ⟨?_, hσS f hfS⟩
        intro h; apply hfd; rw [← hσd] at h; exact σ.injective h
    · intro f hf
      by_cases hfd : f = d
      · subst hfd; simp [m']; have := hm1 _ hd; omega
      · simp [m', Function.update_of_ne hfd]; exact hm1 f (Finset.mem_of_mem_erase hf)
    · intro f hf hff
      have hfe := Finset.ne_of_mem_erase hf
      by_cases hfd : f = d
      · subst hfd; simp [m']; have := hm1 _ he; have := hm1 _ hd; omega
      · rw [hσ'f f hfd hfe] at hff
        simp [m', Function.update_of_ne hfd]
        exact hm2 f (Finset.mem_of_mem_erase hf) hff

end Contraction

noncomputable def Mt (q s t : ℝ) : Matrix (Bool × Bool) (Bool × Bool) ℝ :=
  fun x y => pLaw q s x * Real.exp (t * (if x.1 && y.2 then 1 else 0))

noncomputable def Ut (q s t : ℝ) : Matrix (Bool × Bool) (Fin 2) ℝ :=
  fun x j => if j = 0 then pLaw q s x else (Real.exp t - 1) * pLaw q s x * (if x.1 then 1 else 0)

noncomputable def Vt : Matrix (Fin 2) (Bool × Bool) ℝ :=
  fun j y => if j = 0 then 1 else (if y.2 then 1 else 0)

lemma Mt_eq (q s t : ℝ) : Mt q s t = Ut q s t * Vt := by
  ext x y
  rcases x with ⟨_ | _, _ | _⟩ <;> rcases y with ⟨_ | _, _ | _⟩ <;>
    simp [Mt, Ut, Vt, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma Nt_eq (q s t : ℝ) : Vt * Ut q s t =
    !![1, (Real.exp t - 1) * q; q, (Real.exp t - 1) * (q * s)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Ut, Vt, Matrix.mul_apply, Fintype.sum_prod_type, pLaw] <;> ring

lemma pow_succ_mul_comm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (U : Matrix m n ℝ) (V : Matrix n m ℝ) (k : ℕ) :
    (U * V) ^ (k + 1) = U * (V * U) ^ k * V := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    simp only [Matrix.mul_assoc]

lemma trace_pow_comm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (U : Matrix m n ℝ) (V : Matrix n m ℝ) (k : ℕ) (hk : 1 ≤ k) :
    ((U * V) ^ k).trace = ((V * U) ^ k).trace := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [pow_succ_mul_comm, Matrix.mul_assoc, Matrix.trace_mul_comm, pow_succ, Matrix.mul_assoc]

lemma two_by_two_sq (N : Matrix (Fin 2) (Fin 2) ℝ) :
    N * N = N.trace • N - N.det • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two] <;> ring

lemma trace_pow_two_by_two (N : Matrix (Fin 2) (Fin 2) ℝ) (a b : ℝ) (hT : a + b = N.trace)
    (hD : a * b = N.det) : ∀ k : ℕ, (N ^ k).trace = a ^ k + b ^ k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  match k, ih with
  | 0, _ => simp; norm_num
  | 1, _ => simp [hT]
  | k + 2, ih =>
    have e : N ^ (k + 2) = N.trace • N ^ (k + 1) - N.det • N ^ k := by
      rw [pow_add, pow_two, two_by_two_sq, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul,
        Matrix.mul_one, ← pow_succ]
    rw [e, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, ih k (by omega),
      ih (k + 1) (by omega), smul_eq_mul, smul_eq_mul, ← hT, ← hD]
    ring

lemma Mt_trace_le (q s t : ℝ) (hq : 0 < q) (hqs : q < s) (hs : s ≤ 1) (ht : 0 < t)
    (k : ℕ) (hk : 2 ≤ k) :
    ((Mt q s t) ^ k).trace ≤
      Real.sqrt ((1 + (Real.exp t - 1) * (q * s)) ^ 2 - 2 * ((Real.exp t - 1) * (q * (s - q)))) ^ k := by
  set c := Real.exp t - 1 with hc
  have hc0 : 0 < c := by rw [hc]; linarith [Real.add_one_lt_exp ht.ne']
  set T := 1 + c * (q * s) with hTdef
  set D := c * (q * (s - q)) with hDdef
  have hD0 : 0 < D := by rw [hDdef]; have : 0 < s - q := by linarith
                         positivity
  have hT0 : 0 < T := by rw [hTdef]; have : 0 < s := by linarith
                         positivity
  have hdisc : 0 ≤ T ^ 2 - 4 * D := by
    have : T ^ 2 - 4 * D = (1 - c * (q * s)) ^ 2 + 4 * c * q ^ 2 := by rw [hTdef, hDdef]; ring
    rw [this]; positivity
  set r := Real.sqrt (T ^ 2 - 4 * D) with hr
  have hr2 : r ^ 2 = T ^ 2 - 4 * D := Real.sq_sqrt hdisc
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hrT : r < T := by
    rw [hr]
    calc Real.sqrt (T ^ 2 - 4 * D) < Real.sqrt (T ^ 2) :=
          Real.sqrt_lt_sqrt hdisc (by linarith)
      _ = T := Real.sqrt_sq hT0.le
  set a := (T + r) / 2
  set b := (T - r) / 2
  have ha : 0 < a := by simp only [a]; linarith
  have hb : 0 < b := by simp only [b]; linarith
  have hN := trace_pow_two_by_two (!![1, c * q; q, c * (q * s)]) a b
    (by simp [Matrix.trace_fin_two, a, b, hTdef]; ring)
    (by simp only [Matrix.det_fin_two_of, a, b]; nlinarith [hr2])
  rw [Mt_eq, trace_pow_comm _ _ k (by omega), Nt_eq, ← hc, hN k]
  have hB1 := lemma_B_1 k k hk le_rfl a b ha hb
  have hk0 : (k : ℝ) ≠ 0 := by have : (2 : ℝ) ≤ k := by exact_mod_cast hk
                               linarith
  rw [div_self hk0, Real.rpow_one] at hB1
  have hab : a ^ 2 + b ^ 2 = T ^ 2 - 2 * D := by simp only [a, b]; nlinarith [hr2]
  rw [hab] at hB1
  have hnn : 0 ≤ T ^ 2 - 2 * D := by rw [← hab]; positivity
  calc a ^ k + b ^ k ≤ (T ^ 2 - 2 * D) ^ ((k : ℝ) / 2) := hB1
    _ = ((T ^ 2 - 2 * D) ^ ((1 : ℝ) / 2)) ^ k := by
      rw [← Real.rpow_mul_natCast hnn]; congr 1; ring
    _ = Real.sqrt (T ^ 2 - 2 * D) ^ k := by rw [Real.sqrt_eq_rpow]


abbrev Edge (n : ℕ) := {e : Sym2 (Fin n) // ¬ e.IsDiag}

/-- the permutation of unordered pairs induced by a vertex permutation -/
def edgePerm {n : ℕ} (p : Equiv.Perm (Fin n)) : Equiv.Perm (Edge n) where
  toFun e := ⟨Sym2.map p e.1, by rw [Sym2.isDiag_map p.injective]; exact e.2⟩
  invFun e := ⟨Sym2.map p.symm e.1, by rw [Sym2.isDiag_map p.symm.injective]; exact e.2⟩
  left_inv e := by
    apply Subtype.ext; simp only [Sym2.map_map]
    have : (⇑p.symm ∘ ⇑p) = id := by funext x; simp
    rw [this, Sym2.map_id]; rfl
  right_inv e := by
    apply Subtype.ext; simp only [Sym2.map_map]
    have : (⇑p ∘ ⇑p.symm) = id := by funext x; simp
    rw [this, Sym2.map_id]; rfl

lemma edgePerm_mk {n : ℕ} (p : Equiv.Perm (Fin n)) (i j : Fin n) (h : ¬ (s(i, j)).IsDiag) :
    (edgePerm p ⟨s(i, j), h⟩).1 = s(p i, p j) := by
  simp [edgePerm, Sym2.map_mk]

/-- the moved pairs -/
def moved {n : ℕ} (p : Equiv.Perm (Fin n)) : Finset (Edge n) :=
  Finset.univ.filter fun e => edgePerm p e ≠ e

/-- the statistic `Y_p = Σ_{e moved} A_e B'_{p(e)}` -/
noncomputable def Yp {n : ℕ} (p : Equiv.Perm (Fin n)) (ω : Config n) : ℝ :=
  ∑ e ∈ moved p, (if (ω e).1 && (ω (edgePerm p e)).2 then 1 else 0)

lemma pLaw_nonneg1 (q s : ℝ) (hq : 0 ≤ q) (hqs : q < s) (hs : s ≤ 1) (x : Bool × Bool) :
    0 ≤ pLaw q s x := by
  rcases x with ⟨_ | _, _ | _⟩ <;> simp [pLaw] <;> nlinarith

lemma pLaw_sum1 (q s : ℝ) : ∑ x : Bool × Bool, pLaw q s x = 1 := by
  simp [Fintype.sum_prod_type, pLaw]; ring

lemma mgf_eq_Zf {n : ℕ} (q s t : ℝ) (p : Equiv.Perm (Fin n)) :
    ∑ ω : Config n, cfgProb q s ω * Real.exp (t * Yp p ω) =
      Zf (pLaw q s) (Mt q s t) (moved p) (edgePerm p) (fun _ => 1) := by
  unfold Zf cfgProb Yp
  apply Finset.sum_congr rfl; intro ω _
  simp only [pow_one, Mt]
  rw [Finset.prod_mul_distrib, Finset.mul_sum, Real.exp_sum, ← mul_assoc,
    ← Finset.prod_mul_prod_compl (moved p) (fun e => pLaw q s (ω e))]
  ring

theorem mgf_bound {n : ℕ} (q s t : ℝ) (hq : 0 < q) (hqs : q < s) (hs : s ≤ 1) (ht : 0 < t)
    (p : Equiv.Perm (Fin n)) :
    ∑ ω : Config n, cfgProb q s ω * Real.exp (t * Yp p ω) ≤
      Real.sqrt ((1 + (Real.exp t - 1) * (q * s)) ^ 2 - 2 * ((Real.exp t - 1) * (q * (s - q))))
        ^ (moved p).card := by
  rw [mgf_eq_Zf]
  have h := Zf_le (pLaw q s) (pLaw_nonneg1 q s hq.le hqs hs) (pLaw_sum1 q s) (Mt q s t)
    (fun x y => mul_nonneg (pLaw_nonneg1 q s hq.le hqs hs x) (Real.exp_pos _).le) _
    (Real.sqrt_nonneg _) (Mt_trace_le q s t hq hqs hs ht) _ (moved p) (edgePerm p) (fun _ => 1) rfl
    (by
      intro f hf
      simp only [moved, Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
      intro h; exact hf ((edgePerm p).injective h))
    (fun _ _ => le_rfl)
    (by
      intro f hf h
      simp only [moved, Finset.mem_filter, Finset.mem_univ, true_and] at hf
      exact absurd h hf)
  simpa using h


lemma sum_erase_eq_sum_edges {n : ℕ} (i : Fin n) (F : Sym2 (Fin n) → ℝ) :
    ∑ j ∈ univ.erase i, F s(i, j) = ∑ e : Edge n, (if i ∈ e.1 then F e.1 else 0) := by
  classical
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun j hj => (⟨s(i, j), ?_⟩ : Edge n)) ?_ ?_ ?_ ?_
  · simp only [mem_erase, mem_univ, and_true] at hj
    simpa [Sym2.mk_isDiag_iff] using Ne.symm hj
  · intro j hj; simp
  · intro a ha b hb h
    simp only [Subtype.mk.injEq] at h
    exact Sym2.congr_right.mp h
  · intro e he
    simp only [mem_filter, mem_univ, true_and] at he
    refine ⟨Sym2.Mem.other he, ?_, ?_⟩
    · simp only [mem_erase, mem_univ, and_true]
      intro h
      apply e.2
      have := Sym2.other_spec he
      rw [← this, h]; simp
    · apply Subtype.ext; exact Sym2.other_spec he
  · intro j hj; rfl

lemma card_mem_edge {n : ℕ} (e : Edge n) :
    (Finset.univ.filter fun i : Fin n => i ∈ e.1).card = 2 := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.inductionOn with
  | hf a b =>
    have hab : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using he
    have : (Finset.univ.filter fun i : Fin n => i ∈ s(a, b)) = {a, b} := by
      ext i; simp [Sym2.mem_iff]
    simp only [this]
    exact Finset.card_pair hab

lemma double_count {n : ℕ} (F : Sym2 (Fin n) → ℝ) :
    ∑ i : Fin n, ∑ j ∈ univ.erase i, F s(i, j) = 2 * ∑ e : Edge n, F e.1 := by
  simp_rw [sum_erase_eq_sum_edges]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro e _
  rw [← Finset.sum_filter, Finset.sum_const, card_mem_edge, nsmul_eq_mul]; norm_num

/-- moved-edge summand on `Sym2` -/
noncomputable def Fm {n : ℕ} (p : Equiv.Perm (Fin n)) (ω : Config n) (e : Sym2 (Fin n)) : ℝ :=
  if h : e.IsDiag then 0 else
    (if edgePerm p ⟨e, h⟩ ≠ ⟨e, h⟩ then
      (if (ω ⟨e, h⟩).1 && (ω (edgePerm p ⟨e, h⟩)).2 then 1 else 0) else 0)

lemma Fm_nonneg {n : ℕ} (p : Equiv.Perm (Fin n)) (ω : Config n) (e : Sym2 (Fin n)) :
    0 ≤ Fm p ω e := by
  unfold Fm; split_ifs <;> norm_num

lemma sum_Fm {n : ℕ} (p : Equiv.Perm (Fin n)) (ω : Config n) :
    ∑ e : Edge n, Fm p ω e.1 = Yp p ω := by
  unfold Yp moved
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl; intro e _
  unfold Fm
  rw [dif_neg e.2]

lemma term_le {n : ℕ} (p : Equiv.Perm (Fin n)) (ω : Config n) (i j : Fin n) (hij : j ≠ i)
    (hpi0 : p i ≠ i) :
    (if A ω i j && B' ω (p i) (p j) then (1 : ℝ) else 0) ≤
      Fm p ω s(i, j) + (if p i = j then 1 else 0) := by
  have hd : ¬ (s(i, j)).IsDiag := by simpa [Sym2.mk_isDiag_iff] using Ne.symm hij
  have hpij : p i ≠ p j := fun h => hij (p.injective h).symm
  have hA : A ω i j = (ω ⟨s(i, j), hd⟩).1 := by simp [A, Ne.symm hij]
  have hB : B' ω (p i) (p j) = (ω (edgePerm p ⟨s(i, j), hd⟩)).2 := by
    have : edgePerm p ⟨s(i, j), hd⟩ = ⟨s(p i, p j), by simpa [Sym2.mk_isDiag_iff] using hpij⟩ :=
      Subtype.ext (edgePerm_mk p i j hd)
    rw [this]; simp [B', hpij]
  rw [hA, hB]
  unfold Fm
  rw [dif_neg hd]
  by_cases hm : edgePerm p ⟨s(i, j), hd⟩ = ⟨s(i, j), hd⟩
  · rw [if_neg (not_not.mpr hm)]
    by_cases hpi : p i = j
    · rw [if_pos hpi]; split_ifs <;> norm_num
    · exfalso
      have h1 := congrArg Subtype.val hm
      rw [edgePerm_mk] at h1
      rcases Sym2.eq_iff.mp h1 with ⟨h2, h3⟩ | ⟨h2, h3⟩
      · exact hpi0 h2
      · exact hpi h2
  · rw [if_pos hm]
    have : (0 : ℝ) ≤ if p i = j then 1 else 0 := by split_ifs <;> norm_num
    linarith

lemma deg_le {n : ℕ} (p : Equiv.Perm (Fin n)) (ω : Config n) (i : Fin n) (hpi0 : p i ≠ i) :
    ∑ j ∈ univ.erase i, (if A ω i j && B' ω (p i) (p j) then (1 : ℝ) else 0) ≤
      1 + ∑ j ∈ univ.erase i, Fm p ω s(i, j) := by
  calc ∑ j ∈ univ.erase i, (if A ω i j && B' ω (p i) (p j) then (1 : ℝ) else 0)
      ≤ ∑ j ∈ univ.erase i, (Fm p ω s(i, j) + (if p i = j then 1 else 0)) := by
        apply Finset.sum_le_sum; intro j hj
        exact term_le p ω i j (Finset.ne_of_mem_erase hj) hpi0
    _ = ∑ j ∈ univ.erase i, Fm p ω s(i, j) + ∑ j ∈ univ.erase i, (if p i = j then (1:ℝ) else 0) :=
        Finset.sum_add_distrib
    _ ≤ ∑ j ∈ univ.erase i, Fm p ω s(i, j) + 1 := by
        gcongr
        rw [Finset.sum_ite_eq]; split_ifs <;> norm_num
    _ = _ := by ring

theorem good_imp_Y {n : ℕ} (q s α : ℝ) (hn : 0 < n) (hlam : 0 ≤ (n : ℝ) * q * s)
    (π πstar : Equiv.Perm (Fin n)) (ω : Config n)
    (hgood : good n q s α (A ω) (B πstar ω) π) (hov : ¬ α < overlap π πstar) :
    (n : ℝ) * (1 - α) * ((n : ℝ) * q * s) / 8 - n / 2 ≤ Yp (πstar.symm * π) ω := by
  classical
  set p := πstar.symm * π with hp
  set lam := (n : ℝ) * q * s with hlamdef
  have hB : ∀ i j, B πstar ω (π i) (π j) = B' ω (p i) (p j) := by
    intro i j; simp [B, p, Equiv.Perm.mul_apply]
  unfold good at hgood
  simp only [hB] at hgood
  set D : Fin n → ℝ := fun i =>
    ∑ j ∈ univ.erase i, (if A ω i j && B' ω (p i) (p j) then (1 : ℝ) else 0) with hD
  set G := Finset.univ.filter fun i : Fin n => lam / 2 ≤ D i with hG
  have hGc : (n : ℝ) * (1 + α) / 2 ≤ G.card := hgood
  have hfix : ∀ i, p i = i ↔ π i = πstar i := by
    intro i; simp only [p, Equiv.Perm.mul_apply]
    constructor
    · intro h; have := congrArg πstar h; simpa using this
    · intro h; rw [h]; simp
  set F := Finset.univ.filter fun i : Fin n => π i = πstar i with hF
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hFc : (F.card : ℝ) ≤ α * n := by
    unfold overlap at hov
    push Not at hov
    rw [← hF] at hov
    have := (mul_le_mul_iff_of_pos_left (show (0:ℝ) < n by exact hnr)).mpr hov
    rw [← mul_assoc, mul_one_div_cancel hnr.ne', one_mul] at this
    linarith
  set H := G.filter fun i => p i ≠ i with hH
  have hHc : (n : ℝ) * (1 - α) / 2 ≤ H.card := by
    have h1 := Finset.card_filter_add_card_filter_not (s := G) (fun i => p i ≠ i)
    have h2 : (G.filter fun i => ¬ p i ≠ i) ⊆ F := by
      intro i hi
      simp only [Finset.mem_filter, not_not] at hi
      simp only [hF, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (hfix i).mp hi.2
    have h3 := Finset.card_le_card h2
    have h4 : (H.card : ℝ) + ((G.filter fun i => ¬ p i ≠ i).card : ℝ) = G.card := by
      rw [← Nat.cast_add]; exact congrArg _ h1
    have h5 : (((G.filter fun i => ¬ p i ≠ i).card : ℕ) : ℝ) ≤ F.card := by exact_mod_cast h3
    linarith
  have hlow : (H.card : ℝ) * (lam / 2) ≤ ∑ i ∈ H, D i := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum; intro i hi
    simp only [hH, hG, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact hi.1
  have hup : ∑ i ∈ H, D i ≤ H.card + 2 * Yp p ω := by
    calc ∑ i ∈ H, D i ≤ ∑ i ∈ H, (1 + ∑ j ∈ univ.erase i, Fm p ω s(i, j)) := by
          apply Finset.sum_le_sum; intro i hi
          simp only [hH, Finset.mem_filter] at hi
          exact deg_le p ω i hi.2
      _ = H.card + ∑ i ∈ H, ∑ j ∈ univ.erase i, Fm p ω s(i, j) := by
          rw [Finset.sum_add_distrib]; simp
      _ ≤ H.card + ∑ i : Fin n, ∑ j ∈ univ.erase i, Fm p ω s(i, j) := by
          gcongr
          · intro i _ _
            exact Finset.sum_nonneg fun j _ => Fm_nonneg p ω _
          · exact Finset.subset_univ _
      _ = H.card + 2 * Yp p ω := by rw [double_count, sum_Fm]
  have hHn : (H.card : ℝ) ≤ n := by
    have := Finset.card_le_univ H
    simp only [Fintype.card_fin] at this
    exact_mod_cast this
  have h1 : (n : ℝ) * (1 - α) / 2 * (lam / 2) ≤ H.card * (lam / 2) :=
    mul_le_mul_of_nonneg_right hHc (by linarith)
  nlinarith


section Prob

variable {n : ℕ}

lemma cfgProb_nonneg1 (q s : ℝ) (hq : 0 ≤ q) (hqs : q < s) (hs : s ≤ 1) (ω : Config n) :
    0 ≤ cfgProb q s ω :=
  Finset.prod_nonneg fun e _ => pLaw_nonneg1 q s hq hqs hs (ω e)

lemma prob_mono1 (q s : ℝ) (hq : 0 ≤ q) (hqs : q < s) (hs : s ≤ 1) (E F : Config n → Prop)
    (h : ∀ ω, E ω → F ω) : prob q s E ≤ prob q s F := by
  classical
  unfold prob
  gcongr with ω
  · exact cfgProb_nonneg1 q s hq hqs hs ω
  · by_cases hE : E ω
    · simp [hE, h ω hE]
    · simp only [hE, if_false]; split_ifs <;> norm_num

lemma prob_union1 {κ : Type*} [Fintype κ] (q s : ℝ) (hq : 0 ≤ q) (hqs : q < s) (hs : s ≤ 1)
    (E : κ → Config n → Prop) :
    prob q s (fun ω => ∃ k, E k ω) ≤ ∑ k, prob q s (E k) := by
  classical
  unfold prob
  rw [Finset.sum_comm]
  gcongr with ω
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (cfgProb_nonneg1 q s hq hqs hs ω)
  split_ifs with h
  · obtain ⟨k, hk⟩ := h
    calc (1 : ℝ) = if E k ω then 1 else 0 := by simp [hk]
      _ ≤ ∑ k', if E k' ω then (1 : ℝ) else 0 :=
        Finset.single_le_sum (f := fun k' => if E k' ω then (1 : ℝ) else 0)
          (fun k' _ => by split_ifs <;> norm_num) (Finset.mem_univ k)
  · exact Finset.sum_nonneg fun k _ => by split_ifs <;> norm_num

lemma chernoff1 (q s : ℝ) (hq : 0 ≤ q) (hqs : q < s) (hs : s ≤ 1) (Y : Config n → ℝ)
    (u t : ℝ) (ht : 0 ≤ t) :
    prob q s (fun ω => u ≤ Y ω) ≤
      Real.exp (-(t * u)) * ∑ ω, cfgProb q s ω * Real.exp (t * Y ω) := by
  classical
  unfold prob
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum; intro ω _
  have h0 := cfgProb_nonneg1 q s hq hqs hs ω
  have hi : (if u ≤ Y ω then (1:ℝ) else 0) ≤ Real.exp (-(t * u)) * Real.exp (t * Y ω) := by
    split_ifs with h
    · rw [← Real.exp_add]; apply Real.one_le_exp; nlinarith
    · positivity
  calc cfgProb q s ω * (if u ≤ Y ω then 1 else 0)
      ≤ cfgProb q s ω * (Real.exp (-(t * u)) * Real.exp (t * Y ω)) :=
        mul_le_mul_of_nonneg_left hi h0
    _ = _ := by ring

lemma prob_congr1 (q s : ℝ) (E F : Config n → Prop) (h : ∀ ω, E ω ↔ F ω) :
    prob q s E = prob q s F := by
  have : E = F := funext fun ω => propext (h ω)
  rw [this]

lemma prob_compl1 (q s : ℝ) (E : Config n → Prop) :
    prob q s E = 1 - prob q s (fun ω => ¬ E ω) := by
  classical
  have h1 : ∑ ω : Config n, cfgProb q s ω = 1 := by
    unfold cfgProb
    rw [← Fintype.prod_sum (fun _ x => pLaw q s x)]
    simp [pLaw_sum1]
  have : prob q s E + prob q s (fun ω => ¬ E ω) = 1 := by
    unfold prob; rw [← Finset.sum_add_distrib]
    trans ∑ ω : Config n, cfgProb q s ω
    · apply Finset.sum_congr rfl; intro ω _; by_cases hE : E ω <;> simp [hE]
    · exact h1
  linarith

end Prob

lemma card_moved_le {n : ℕ} (p : Equiv.Perm (Fin n)) : (moved p).card ≤ n ^ 2 := by
  calc (moved p).card ≤ Fintype.card (Edge n) := Finset.card_le_univ _
    _ = n.choose 2 := by rw [Sym2.card_subtype_not_diag, Fintype.card_fin]
    _ ≤ n ^ 2 := by
      rw [Nat.choose_two_right]
      calc n * (n - 1) / 2 ≤ n * (n - 1) := Nat.div_le_self _ _
        _ ≤ n * n := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
        _ = n ^ 2 := (sq n).symm

theorem bad_bound {n : ℕ} (hn : 0 < n) (q s α t : ℝ) (hq : 0 < q) (hqs : q < s) (hs : s ≤ 1)
    (ht : 0 < t) (πstar : Equiv.Perm (Fin n)) :
    prob q s (fun ω => ∃ π, good n q s α (A ω) (B πstar ω) π ∧ ¬ α < overlap π πstar) ≤
      Real.exp (n * Real.log n - t * ((n : ℝ) * (1 - α) * ((n : ℝ) * q * s) / 8 - n / 2) +
        (n : ℝ) ^ 2 * (q ^ 2 * Real.exp t + (q * s) ^ 2 * Real.exp t ^ 2 / 2)) := by
  classical
  set u := (n : ℝ) * (1 - α) * ((n : ℝ) * q * s) / 8 - n / 2 with hu
  set c := Real.exp t - 1 with hc
  have hc0 : 0 < c := by rw [hc]; linarith [Real.add_one_lt_exp ht.ne']
  have hcz : c ≤ Real.exp t := by rw [hc]; linarith
  set L2 := (1 + c * (q * s)) ^ 2 - 2 * (c * (q * (s - q))) with hL2
  have hL2e : L2 - 1 = 2 * c * q ^ 2 + c ^ 2 * (q * s) ^ 2 := by rw [hL2]; ring
  have hL21 : 1 ≤ L2 := by have : 0 ≤ 2 * c * q ^ 2 + c ^ 2 * (q * s) ^ 2 := by positivity
                           linarith
  have hs0 : 0 < s := by linarith
  have hlam : 0 ≤ (n : ℝ) * q * s := by positivity
  -- per permutation bound
  have hper : ∀ π : Equiv.Perm (Fin n),
      prob q s (fun ω => good n q s α (A ω) (B πstar ω) π ∧ ¬ α < overlap π πstar) ≤
        Real.exp (-(t * u)) * Real.exp ((n : ℝ) ^ 2 * ((L2 - 1) / 2)) := by
    intro π
    have h1 := prob_mono1 q s hq.le hqs hs
      (fun ω => good n q s α (A ω) (B πstar ω) π ∧ ¬ α < overlap π πstar)
      (fun ω => u ≤ Yp (πstar.symm * π) ω)
      (fun ω h => good_imp_Y q s α hn hlam π πstar ω h.1 h.2)
    have h2 := chernoff1 q s hq.le hqs hs (Yp (πstar.symm * π)) u t ht.le
    have h3 := mgf_bound q s t hq hqs hs ht (πstar.symm * π)
    rw [← hc, ← hL2] at h3
    have h4 : Real.sqrt L2 ^ (moved (πstar.symm * π)).card ≤
        Real.exp ((n : ℝ) ^ 2 * ((L2 - 1) / 2)) := by
      have hs1 : Real.sqrt L2 ≤ Real.exp ((L2 - 1) / 2) := by
        rw [Real.exp_half]
        apply Real.sqrt_le_sqrt
        linarith [Real.add_one_le_exp (L2 - 1)]
      have hs0 : 1 ≤ Real.sqrt L2 := by rw [show (1:ℝ) = Real.sqrt 1 by simp]
                                        exact Real.sqrt_le_sqrt hL21
      calc Real.sqrt L2 ^ (moved (πstar.symm * π)).card ≤ Real.sqrt L2 ^ (n ^ 2) :=
            pow_le_pow_right₀ hs0 (card_moved_le _)
        _ ≤ Real.exp ((L2 - 1) / 2) ^ (n ^ 2) := pow_le_pow_left₀ (by linarith) hs1 _
        _ = Real.exp ((n : ℝ) ^ 2 * ((L2 - 1) / 2)) := by
          rw [← Real.exp_nat_mul]; push_cast; ring_nf
    calc _ ≤ _ := h1
      _ ≤ _ := h2
      _ ≤ Real.exp (-(t * u)) * Real.sqrt L2 ^ (moved (πstar.symm * π)).card :=
          mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
      _ ≤ _ := mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le
  have hU := prob_union1 q s hq.le hqs hs
    (fun π ω => good n q s α (A ω) (B πstar ω) π ∧ ¬ α < overlap π πstar)
  refine hU.trans ?_
  calc ∑ π : Equiv.Perm (Fin n), prob q s
          (fun ω => good n q s α (A ω) (B πstar ω) π ∧ ¬ α < overlap π πstar)
      ≤ ∑ _π : Equiv.Perm (Fin n), Real.exp (-(t * u)) * Real.exp ((n : ℝ) ^ 2 * ((L2 - 1) / 2)) :=
        Finset.sum_le_sum fun π _ => hper π
    _ = (n.factorial : ℝ) * (Real.exp (-(t * u)) * Real.exp ((n : ℝ) ^ 2 * ((L2 - 1) / 2))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ Real.exp (n * Real.log n) * (Real.exp (-(t * u)) *
          Real.exp ((n : ℝ) ^ 2 * ((L2 - 1) / 2))) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have hnr : (0 : ℝ) < n := by exact_mod_cast hn
        rw [← Real.log_le_log_iff (by positivity) (Real.exp_pos _), Real.log_exp,
          ← Real.log_pow]
        apply Real.log_le_log (by positivity)
        exact_mod_cast Nat.factorial_le_pow n
    _ ≤ _ := by
        rw [← Real.exp_add, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have : (L2 - 1) / 2 ≤ q ^ 2 * Real.exp t + (q * s) ^ 2 * Real.exp t ^ 2 / 2 := by
          rw [hL2e]
          have h1 : c * q ^ 2 ≤ Real.exp t * q ^ 2 := mul_le_mul_of_nonneg_right hcz (sq_nonneg _)
          have h2 : c ^ 2 ≤ Real.exp t ^ 2 := pow_le_pow_left₀ hc0.le hcz 2
          have h3 : c ^ 2 * (q * s) ^ 2 ≤ Real.exp t ^ 2 * (q * s) ^ 2 :=
            mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
          nlinarith
        have h5 : (n : ℝ) ^ 2 * ((L2 - 1) / 2) ≤
            (n : ℝ) ^ 2 * (q ^ 2 * Real.exp t + (q * s) ^ 2 * Real.exp t ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left this (sq_nonneg _)
        linarith


theorem exponent_le (α μ : ℝ) (hα : 0 < α ∧ α < 1) (hμ0 : 0 < μ) (hμ : μ < 1 / 2)
    (nr ℓ q s : ℝ) (hn : 0 < nr) (hℓ0 : 0 ≤ ℓ) (hq : 0 < q) (hs : 0 < s)
    (hlam : 16 / (μ * (1 - α)) ≤ nr * q * s)
    (hF2 : q ≤ 2 * s * Real.exp (-(μ * ℓ))) (hF3 : q * s ≤ Real.exp (-(2 * μ * ℓ)))
    (hℓ1 : 20 / (3 * μ / 4 * (1 - α)) ≤ ℓ)
    (hℓ2 : 16 / 5 * (5 / 2 * (16 / (μ * (1 - α))) + 1) ≤ ℓ) :
    nr * ℓ - 3 * μ / 4 * ℓ * (nr * (1 - α) * (nr * q * s) / 8 - nr / 2) +
      nr ^ 2 * (q ^ 2 * Real.exp (3 * μ / 4 * ℓ) +
        (q * s) ^ 2 * Real.exp (3 * μ / 4 * ℓ) ^ 2 / 2) ≤ -nr := by
  set δ := 3 * μ / 4 with hδ
  set lam := nr * q * s with hlamdef
  set lam0 := 16 / (μ * (1 - α)) with hlam0
  have h1α : 0 < 1 - α := by linarith
  have hlam0pos : 0 < lam0 := by positivity
  have hlampos : 0 < lam := by positivity
  -- term 1
  have h1 : nr ^ 2 * (q ^ 2 * Real.exp (δ * ℓ)) ≤ 2 * nr * lam := by
    have e1 : Real.exp (-(μ * ℓ)) * Real.exp (δ * ℓ) ≤ 1 := by
      rw [← Real.exp_add]; apply Real.exp_le_one_iff.mpr; rw [hδ]; nlinarith
    have : q ^ 2 * Real.exp (δ * ℓ) ≤ q * (2 * s) := by
      calc q ^ 2 * Real.exp (δ * ℓ) = q * (q * Real.exp (δ * ℓ)) := by ring
        _ ≤ q * ((2 * s * Real.exp (-(μ * ℓ))) * Real.exp (δ * ℓ)) := by
          gcongr
        _ = q * (2 * s) * (Real.exp (-(μ * ℓ)) * Real.exp (δ * ℓ)) := by ring
        _ ≤ q * (2 * s) * 1 := by gcongr
        _ = q * (2 * s) := mul_one _
    calc nr ^ 2 * (q ^ 2 * Real.exp (δ * ℓ)) ≤ nr ^ 2 * (q * (2 * s)) := by gcongr
      _ = 2 * nr * lam := by rw [hlamdef]; ring
  -- term 2
  have h2 : nr ^ 2 * ((q * s) ^ 2 * Real.exp (δ * ℓ) ^ 2 / 2) ≤ nr * lam / 2 := by
    have e2 : Real.exp (-(2 * μ * ℓ)) * Real.exp (δ * ℓ) ^ 2 ≤ 1 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; apply Real.exp_le_one_iff.mpr; rw [hδ]; push_cast
      nlinarith
    have hp0 : 0 ≤ q * s := by positivity
    have : (q * s) * Real.exp (δ * ℓ) ^ 2 ≤ 1 := by
      calc (q * s) * Real.exp (δ * ℓ) ^ 2 ≤ Real.exp (-(2 * μ * ℓ)) * Real.exp (δ * ℓ) ^ 2 := by
            gcongr
        _ ≤ 1 := e2
    calc nr ^ 2 * ((q * s) ^ 2 * Real.exp (δ * ℓ) ^ 2 / 2)
        = nr * lam * ((q * s) * Real.exp (δ * ℓ) ^ 2) / 2 := by rw [hlamdef]; ring
      _ ≤ nr * lam * 1 / 2 := by gcongr
      _ = nr * lam / 2 := by ring
  -- bracket
  set br := 5 / 2 - δ * (1 - α) * ℓ / 8 with hbr
  have hbr0 : br ≤ 0 := by
    rw [hbr]
    have : 20 ≤ δ * (1 - α) * ℓ := by
      have hpos : 0 < δ * (1 - α) := by rw [hδ]; positivity
      rw [div_le_iff₀ hpos] at hℓ1; linarith
    linarith
  have hbrl : nr * lam * br ≤ nr * lam0 * br := by
    have := mul_le_mul_of_nonpos_right hlam hbr0
    nlinarith
  have hkey : lam0 * (δ * (1 - α) / 8) = 3 / 2 := by
    rw [hlam0, hδ]; field_simp; ring
  have hE : nr * ℓ - δ * ℓ * (nr * (1 - α) * lam / 8 - nr / 2) +
      nr ^ 2 * (q ^ 2 * Real.exp (δ * ℓ) + (q * s) ^ 2 * Real.exp (δ * ℓ) ^ 2 / 2) ≤
      nr * ℓ * (1 + δ / 2) + nr * lam * br := by
    rw [hbr]; nlinarith
  have hE2 : nr * lam0 * br = nr * (5 / 2 * lam0) - nr * ℓ * (lam0 * (δ * (1 - α) / 8)) := by
    rw [hbr]; ring
  rw [hkey] at hE2
  have hδs : δ / 2 ≤ 3 / 16 := by rw [hδ]; linarith
  have hfin : nr * ℓ * (1 + δ / 2) + nr * (5 / 2 * lam0) - nr * ℓ * (3 / 2) ≤ -nr := by
    have : 5 / 2 * lam0 + 1 ≤ 5 / 16 * ℓ := by rw [hlam0]; linarith
    have h3 : nr * ℓ * (δ / 2) ≤ nr * ℓ * (3 / 16) := by
      apply mul_le_mul_of_nonneg_left hδs; positivity
    nlinarith
  linarith

end P44
end GraphAlignment.Possible

open GraphAlignment.Possible Filter Topology

theorem solution (α βe γe : ℝ) (hα : 0 < α ∧ α < 1) (hβe : 0 < βe) (hγe : 0 < γe)
    (q s : ℕ → ℝ) (hqs : ∀ n, 0 ≤ q n ∧ q n < s n ∧ s n ≤ 1)
    (h6 : ∀ᶠ n : ℕ in atTop, Cond6 α βe γe n (q n) (s n))
    (πstar : ∀ n : ℕ, Equiv.Perm (Fin n)) :
    Tendsto (fun n : ℕ => prob (q n) (s n)
        (fun ω : Config n => ∀ π : Equiv.Perm (Fin n),
          good n (q n) (s n) α (A ω) (B (πstar n) ω) π → α < overlap π (πstar n)))
      atTop (𝓝 1) := by
  set μ := min γe βe with hμdef
  have hμ0 : 0 < μ := lt_min hγe hβe
  have h1α : 0 < 1 - α := by linarith [hα.2]
  -- γe < 1/2
  have hγ : γe < 1 / 2 := by
    obtain ⟨n0, hc, hn1⟩ := (h6.and (eventually_ge_atTop 1)).exists
    by_contra hcon
    push Not at hcon
    have hn0r : (1 : ℝ) ≤ n0 := by exact_mod_cast hn1
    have hn0p : (0 : ℝ) < n0 := by linarith
    have h20 : 20 ≤ (n0 : ℝ) * q n0 * s n0 :=
      (le_max_left _ _).trans ((le_max_left _ _).trans hc.1)
    have hqs' : q n0 * s n0 ≤ (n0 : ℝ) ^ (-2 * γe) := hc.2.2.2
    have hpow : (n0 : ℝ) * (n0 : ℝ) ^ (-2 * γe) ≤ 1 := by
      have : (n0 : ℝ) * (n0 : ℝ) ^ (-2 * γe) = (n0 : ℝ) ^ (1 + -2 * γe) := by
        rw [Real.rpow_add hn0p, Real.rpow_one]
      rw [this]
      exact Real.rpow_le_one_of_one_le_of_nonpos hn0r (by linarith)
    have : (n0 : ℝ) * (q n0 * s n0) ≤ (n0 : ℝ) * (n0 : ℝ) ^ (-2 * γe) :=
      mul_le_mul_of_nonneg_left hqs' hn0p.le
    nlinarith
  have hμ : μ < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) hγ
  have hlog := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hl1 := hlog.eventually_ge_atTop (20 / (3 * μ / 4 * (1 - α)))
  have hl2 := hlog.eventually_ge_atTop (16 / 5 * (5 / 2 * (16 / (μ * (1 - α))) + 1))
  have hbad : ∀ᶠ n : ℕ in atTop, prob (q n) (s n) (fun ω : Config n => ∃ π : Equiv.Perm (Fin n),
      good n (q n) (s n) α (A ω) (B (πstar n) ω) π ∧ ¬ α < overlap π (πstar n)) ≤
        Real.exp (-(n : ℝ)) := by
    filter_upwards [h6, hl1, hl2, eventually_ge_atTop 2] with n hc hℓ1 hℓ2 hn2
    simp only [Function.comp] at hℓ1 hℓ2
    obtain ⟨hq0, hqs1, hs1⟩ := hqs n
    have hnr : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    have hnp : (0 : ℝ) < n := by linarith
    have hℓ0 : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
    have hℓp : 0 < Real.log n := Real.log_pos (by linarith)
    have h20 : 20 ≤ (n : ℝ) * q n * s n :=
      (le_max_left _ _).trans ((le_max_left _ _).trans hc.1)
    have hs0 : 0 < s n := by linarith
    have hq : 0 < q n := by
      rcases hq0.lt_or_eq with h | h
      · exact h
      · rw [← h] at h20; simp at h20; linarith
    have hlam : 16 / (μ * (1 - α)) ≤ (n : ℝ) * q n * s n := (le_max_right _ _).trans hc.1
    have hE1 : (n : ℝ) ^ (-βe) ≤ Real.exp (-(μ * Real.log n)) := by
      rw [Real.rpow_def_of_pos hnp]; apply Real.exp_le_exp.mpr
      have : μ ≤ βe := min_le_right _ _
      nlinarith
    have hF3 : q n * s n ≤ Real.exp (-(2 * μ * Real.log n)) := by
      have h := hc.2.2.2
      rw [Real.rpow_def_of_pos hnp] at h
      refine h.trans (Real.exp_le_exp.mpr ?_)
      have : μ ≤ γe := min_le_left _ _
      nlinarith
    have hF2 : q n ≤ 2 * s n * Real.exp (-(μ * Real.log n)) := by
      have h := hc.2.2.1
      set E := Real.exp (-(μ * Real.log n))
      by_cases hss : s n ^ 2 ≤ 1 / 2
      · have h' : 2 * q n * (1 - s n ^ 2) / s n ≤ E := h.trans hE1
        rw [div_le_iff₀ hs0] at h'
        have : q n ≤ 2 * q n * (1 - s n ^ 2) := by nlinarith
        have hE0 : 0 < E := Real.exp_pos _
        nlinarith
      · push Not at hss
        have hEE : Real.exp (-(2 * μ * Real.log n)) ≤ E := by
          apply Real.exp_le_exp.mpr; nlinarith
        have : q n * s n ≤ E := hF3.trans hEE
        nlinarith
    have hb := P44.bad_bound (n := n) (by omega) (q n) (s n) α (3 * μ / 4 * Real.log n) hq hqs1 hs1
      (by positivity) (πstar n)
    refine hb.trans (Real.exp_le_exp.mpr ?_)
    exact P44.exponent_le α μ hα hμ0 hμ n (Real.log n) (q n) (s n) hnp hℓ0 hq hs0 hlam hF2 hF3
      hℓ1 hℓ2
  have hexp : Tendsto (fun n : ℕ => Real.exp (-(n : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
  have h0 : Tendsto (fun n : ℕ => prob (q n) (s n) (fun ω : Config n => ∃ π : Equiv.Perm (Fin n),
      good n (q n) (s n) α (A ω) (B (πstar n) ω) π ∧ ¬ α < overlap π (πstar n))) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp ?_ hbad
    filter_upwards with n
    obtain ⟨hq0, hqs1, hs1⟩ := hqs n
    classical
    unfold prob
    apply Finset.sum_nonneg; intro ω _
    apply mul_nonneg (P44.cfgProb_nonneg1 _ _ hq0 hqs1 hs1 ω); split_ifs <;> norm_num
  have := h0.const_sub 1
  rw [sub_zero] at this
  refine this.congr (fun n => ?_)
  rw [P44.prob_compl1 (q n) (s n) (fun ω : Config n => ∀ π : Equiv.Perm (Fin n),
      good n (q n) (s n) α (A ω) (B (πstar n) ω) π → α < overlap π (πstar n))]
  congr 1
  apply P44.prob_congr1
  intro ω
  push Not
  rfl
