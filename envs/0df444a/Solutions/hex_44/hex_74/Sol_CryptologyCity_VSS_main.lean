-- Prove2me | solution 1 for CryptologyCity.VSS.main
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-01T00:22:32.238157+00:00
-- url     : https://prove2.me/submissions/7a4725e3-046c-4cba-a3e5-6e967b40be5e

import Definitions.hex_e5.hex_71.Def_CityVSS
import Mathlib
import Theorems.hex_8a.hex_5f.Thm_CryptologyCity_pedersen_binding


namespace CryptologyCity.VSS
open Finset
set_option linter.unusedSectionVars false

variable {G : Type*} [Group G] {p : ℕ} [Fact p.Prime]

section
variable {g : G} (hg : IsCyclicGroupOfOrder g p)
include hg

lemma gpow_mod (k : ℕ) : g ^ (k % p) = g ^ k := by
  rw [← hg.orderOf_eq, pow_mod_orderOf]

lemma gpow_add (a b : ZMod p) : g ^ (a + b).val = g ^ a.val * g ^ b.val := by
  rw [ZMod.val_add, gpow_mod hg, pow_add]

lemma gpow_mul (a b : ZMod p) : (g ^ a.val) ^ b.val = g ^ (a * b).val := by
  rw [ZMod.val_mul, gpow_mod hg, pow_mul]

lemma gpow_zero : g ^ (0 : ZMod p).val = 1 := by simp

lemma gpow_inj {a b : ZMod p} (h : g ^ a.val = g ^ b.val) : a = b := by
  rw [pow_eq_pow_iff_modEq, hg.orderOf_eq] at h
  apply ZMod.val_injective
  have ha := ZMod.val_lt a; have hb := ZMod.val_lt b
  exact Nat.ModEq.eq_of_lt_of_lt h ha hb

lemma exists_log (x : G) : ∃ a : ZMod p, g ^ a.val = x := by
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (hg.generates x)
  refine ⟨(k : ZMod p), ?_⟩
  rw [← hk, ← zpow_natCast, ZMod.val_intCast, ← hg.orderOf_eq, zpow_mod_orderOf]

lemma list_prod_gpow {ι : Type*} (l : List ι) (f : ι → ZMod p) :
    (l.map fun j => g ^ (f j).val).prod = g ^ (l.map f).sum.val := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.prod_cons, ih, gpow_add hg]

/-- `evalCommit` of a vector of `g`-powers. -/
lemma evalCommit_gpow {t : ℕ} (e : Fin (t + 1) → ZMod p) (x : ZMod p) :
    evalCommit (fun j => g ^ (e j).val) x = g ^ (∑ j, e j * x ^ j.val).val := by
  unfold evalCommit
  simp_rw [gpow_mul hg]
  rw [list_prod_gpow hg (List.finRange (t + 1)) (fun j => e j * x ^ j.val), ← List.ofFn_eq_map,
    List.sum_ofFn]

end

lemma poly_eq_sum {t : ℕ} (s : ZMod p) (c : Fin t → ZMod p) (x : ZMod p) :
    poly s c x = ∑ j : Fin (t + 1), (Fin.cons s c : Fin (t + 1) → ZMod p) j * x ^ j.val := by
  rw [Fin.sum_univ_succ]; simp [poly]

lemma feldmanCommit_eq (g : G) {t : ℕ} (s : ZMod p) (c : Fin t → ZMod p) :
    feldmanCommit g s c = fun j => g ^ ((Fin.cons s c : Fin (t + 1) → ZMod p) j).val := by
  funext j; refine Fin.cases ?_ (fun j => ?_) j <;> simp [feldmanCommit]

end CryptologyCity.VSS


namespace CryptologyCity.VSS
open Finset Polynomial
set_option linter.unusedSectionVars false

variable {p : ℕ} [Fact p.Prime]

noncomputable def polyP {t : ℕ} (s : ZMod p) (c : Fin t → ZMod p) : (ZMod p)[X] :=
  C s + ∑ j : Fin t, C (c j) * X ^ (j.val + 1)

lemma polyP_eval {t : ℕ} (s : ZMod p) (c : Fin t → ZMod p) (x : ZMod p) :
    (polyP s c).eval x = poly s c x := by
  simp [polyP, poly, eval_finsetSum]

lemma polyP_degree_lt {t : ℕ} (s : ZMod p) (c : Fin t → ZMod p) :
    (polyP s c).degree < (t + 1 : ℕ) := by
  unfold polyP
  refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ ?_)
  · exact lt_of_le_of_lt degree_C_le (by exact_mod_cast Nat.succ_pos t)
  · refine lt_of_le_of_lt (degree_sum_le _ _) ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro j _
    refine lt_of_le_of_lt (degree_C_mul_X_pow_le _ _) ?_
    exact_mod_cast (by omega : j.val + 1 < t + 1)

lemma basisOn_eval_zero {n : ℕ} (α : Fin n → ZMod p) (S : Finset (Fin n)) (i : Fin n) :
    (Lagrange.basis S α i).eval 0 = lamOn α S i := by
  rw [Lagrange.basis, eval_prod, lamOn]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [Lagrange.basisDivisor]
  simp only [eval_mul, eval_C, eval_sub, eval_X]
  rw [div_eq_mul_inv, ← neg_sub (α k) (α i), inv_neg]; ring

lemma reconOn_eval {n : ℕ} (α : Fin n → ZMod p) (hα : Function.Injective α)
    (S : Finset (Fin n)) (P : (ZMod p)[X]) (hP : P.degree < S.card) :
    reconOn α S (fun i => P.eval (α i)) = P.eval 0 := by
  have h := Lagrange.eq_interpolate (s := S) (v := α) (hα.injOn) hP
  conv_rhs => rw [h]
  simp [reconOn, Lagrange.interpolate_apply, eval_finsetSum, basisOn_eval_zero, mul_comm]

lemma reconOn_congr {n : ℕ} (α : Fin n → ZMod p) (S : Finset (Fin n)) {v w : Fin n → ZMod p}
    (h : ∀ i ∈ S, v i = w i) : reconOn α S v = reconOn α S w := by
  unfold reconOn; exact Finset.sum_congr rfl fun i hi => by rw [h i hi]

lemma reconOn_poly {n t : ℕ} (α : Fin n → ZMod p) (hα : Function.Injective α)
    (S : Finset (Fin n)) (hS : S.card = t + 1) (s : ZMod p) (c : Fin t → ZMod p)
    (v : Fin n → ZMod p) (hv : ∀ i ∈ S, v i = poly s c (α i)) :
    reconOn α S v = s := by
  rw [reconOn_congr α S hv]
  have := reconOn_eval α hα S (polyP s c) (by rw [hS]; exact polyP_degree_lt s c)
  simp only [polyP_eval] at this
  rw [this]; simp [poly]

end CryptologyCity.VSS


namespace CryptologyCity.VSS
open Finset Polynomial
set_option linter.unusedSectionVars false

variable {G : Type*} [Group G] {p : ℕ} [Fact p.Prime]

noncomputable def ePoly {t : ℕ} (e : Fin (t + 1) → ZMod p) : (ZMod p)[X] :=
  ∑ j : Fin (t + 1), C (e j) * X ^ j.val

lemma ePoly_eval {t : ℕ} (e : Fin (t + 1) → ZMod p) (x : ZMod p) :
    (ePoly e).eval x = ∑ j, e j * x ^ j.val := by
  simp [ePoly, eval_finsetSum]

lemma ePoly_degree_lt {t : ℕ} (e : Fin (t + 1) → ZMod p) : (ePoly e).degree < (t + 1 : ℕ) := by
  unfold ePoly
  refine lt_of_le_of_lt (degree_sum_le _ _) ?_
  rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
  intro j _
  refine lt_of_le_of_lt (degree_C_mul_X_pow_le _ _) ?_
  exact_mod_cast j.isLt

lemma ePoly_eval_zero {t : ℕ} (e : Fin (t + 1) → ZMod p) : (ePoly e).eval 0 = e 0 := by
  rw [ePoly_eval, Fin.sum_univ_succ]; simp

lemma reconOn_add_smul {n : ℕ} (α : Fin n → ZMod p) (S : Finset (Fin n)) (v w : Fin n → ZMod p)
    (z : ZMod p) : reconOn α S (fun i => v i + z * w i) = reconOn α S v + z * reconOn α S w := by
  simp only [reconOn, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun i _ => by ring

section
variable {g : G} (hg : IsCyclicGroupOfOrder g p)
include hg

lemma pedersen_eq (z m r : ZMod p) : pedersen g (g ^ z.val) m r = g ^ (m + z * r).val := by
  rw [pedersen, gpow_mul hg, gpow_add hg]

lemma dealerWins_open (h : G) {n t : ℕ} (α : Fin n → ZMod p) (hα : Function.Injective α)
    (C : Fin (t + 1) → G) (sh : Fin n → ZMod p × ZMod p) (S : Finset (Fin n))
    (hS : S.card = t + 1) (hv : ∀ i ∈ S, pedersenCheck g h C (α i) (sh i)) :
    C 0 = pedersen g h (reconOn α S fun i => (sh i).1) (reconOn α S fun i => (sh i).2) := by
  obtain ⟨z, rfl⟩ := exists_log hg h
  choose e he using fun j => exists_log hg (C j)
  have hC : C = fun j => g ^ (e j).val := funext fun j => (he j).symm
  subst hC
  have key : ∀ i ∈ S, (sh i).1 + z * (sh i).2 = (ePoly e).eval (α i) := by
    intro i hi
    have := hv i hi
    rw [pedersenCheck, pedersen_eq hg, evalCommit_gpow hg] at this
    rw [ePoly_eval]; exact gpow_inj hg this
  rw [pedersen_eq hg, ← reconOn_add_smul, reconOn_congr α S key,
    reconOn_eval α hα S _ (by rw [hS]; exact ePoly_degree_lt e), ePoly_eval_zero]

end

theorem pedersen_binding' [Fintype G] [DecidableEq G] (g : G) (hg : IsCyclicGroupOfOrder g p)
    {n t : ℕ} (α : Fin n → ZMod p)
    (hα : Function.Injective α) (A : CheatingDealer G p t n) :
    vssBindingGame g α A true ≤ pedersenBindingAdv g p (dealerToBinding α A) := by
  classical
  unfold vssBindingGame pedersenBindingAdv pedersenBindingGame dealerToBinding
  simp only [PMF.bind_apply, PMF.bind_map]
  refine ENNReal.tsum_le_tsum fun h => mul_le_mul_right ?_ _
  refine ENNReal.tsum_le_tsum fun out => mul_le_mul_right ?_ _
  simp only [Function.comp, PMF.pure_apply]
  by_cases hw : dealerWins g h α out
  · obtain ⟨hS, hS', hv, hne⟩ := hw
    have o1 := dealerWins_open hg h α hα out.1 out.2.1 _ hS
      (fun i hi => hv i (Finset.mem_union_left _ hi))
    have o2 := dealerWins_open hg h α hα out.1 out.2.1 _ hS'
      (fun i hi => hv i (Finset.mem_union_right _ hi))
    have : decide (out.1 0 = pedersen g h (reconOn α out.2.2.1 fun i => (out.2.1 i).1)
        (reconOn α out.2.2.1 fun i => (out.2.1 i).2) ∧
      out.1 0 = pedersen g h (reconOn α out.2.2.2 fun i => (out.2.1 i).1)
        (reconOn α out.2.2.2 fun i => (out.2.1 i).2) ∧
      (reconOn α out.2.2.1 fun i => (out.2.1 i).1) ≠
        (reconOn α out.2.2.2 fun i => (out.2.1 i).1)) = true := by
      simp only [decide_eq_true_eq]; exact ⟨o1, o2, hne⟩
    simp only [this]; split_ifs <;> simp
  · simp [hw]

end CryptologyCity.VSS


namespace CryptologyCity.VSS

lemma uniform_map_equiv' {α β : Type*} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    (e : α ≃ β) : (PMF.uniformOfFintype α).map e = PMF.uniformOfFintype β := by
  ext b
  simp only [PMF.map_apply, PMF.uniformOfFintype_apply]
  rw [tsum_eq_single (e.symm b)]
  · simp [Fintype.card_congr e]
  · intro a ha; have : b ≠ e a := fun h => ha (by simp [h]); simp [this]

lemma uniform_bind_bind {A B γ : Type*} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
    (f : A → B → PMF γ) :
    (PMF.uniformOfFintype A).bind (fun a => (PMF.uniformOfFintype B).bind (f a)) =
      (PMF.uniformOfFintype (A × B)).bind (fun x => f x.1 x.2) := by
  ext c
  simp only [PMF.bind_apply, PMF.uniformOfFintype_apply, tsum_fintype, Fintype.card_prod]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Nat.cast_mul, ENNReal.mul_inv (by simp) (by simp)]
  ring

end CryptologyCity.VSS


namespace CryptologyCity.VSS
open Finset

theorem feldman_binding' {G : Type*} [Group G] {p : ℕ} [Fact p.Prime] (g : G)
    (hg : IsCyclicGroupOfOrder g p) {t : ℕ} (C : Fin (t + 1) → G) :
    ∃ (s : ZMod p) (c : Fin t → ZMod p), C = feldmanCommit g s c ∧
      ∀ x σ : ZMod p, feldmanCheck g C x σ ↔ σ = poly s c x := by
  choose e he using fun j => exists_log hg (C j)
  have hC : C = feldmanCommit g (e 0) (fun j => e j.succ) := by
    rw [feldmanCommit_eq]; funext j
    refine Fin.cases ?_ (fun j => ?_) j <;> simp [he]
  refine ⟨e 0, fun j => e j.succ, hC, fun x σ => ?_⟩
  rw [feldmanCheck, hC, feldmanCommit_eq, evalCommit_gpow hg, poly_eq_sum]
  have : (Fin.cons (e 0) (fun j => e j.succ) : Fin (t + 1) → ZMod p) = e := by
    funext j; refine Fin.cases ?_ (fun j => ?_) j <;> simp
  rw [this]
  exact ⟨gpow_inj hg, fun h => h ▸ rfl⟩

end CryptologyCity.VSS


namespace CryptologyCity.VSS
open Finset

theorem feldman_consistent' {G : Type*} [Group G] {p : ℕ} [Fact p.Prime] (g : G)
    (hg : IsCyclicGroupOfOrder g p) {n t : ℕ} (α : Fin n → ZMod p)
    (hα : Function.Injective α) (C : Fin (t + 1) → G) (σ : Fin n → ZMod p)
    (S S' : Finset (Fin n)) (hS : S.card = t + 1) (hS' : S'.card = t + 1)
    (hv : ∀ i ∈ S ∪ S', feldmanCheck g C (α i) (σ i)) :
    reconOn α S σ = reconOn α S' σ ∧ g ^ (reconOn α S σ).val = C 0 := by
  obtain ⟨s, c, hC, hchk⟩ := feldman_binding' g hg C
  have h1 := reconOn_poly α hα S hS s c σ fun i hi =>
    (hchk _ _).1 (hv i (Finset.mem_union_left _ hi))
  have h2 := reconOn_poly α hα S' hS' s c σ fun i hi =>
    (hchk _ _).1 (hv i (Finset.mem_union_right _ hi))
  refine ⟨h1.trans h2.symm, ?_⟩
  rw [h1, hC]; simp [feldmanCommit]

end CryptologyCity.VSS


namespace CryptologyCity.VSS
open Finset Polynomial
set_option linter.unusedSectionVars false

variable {G : Type*} [Group G] {p : ℕ} [Fact p.Prime]

/-- Uniform law pushed through `f ∘ e` for a bijection `e` equals the law through `f`. -/
lemma uniform_map_equiv {Ω β : Type*} [Fintype Ω] [Nonempty Ω] (e : Ω ≃ Ω) (f : Ω → β) :
    (PMF.uniformOfFintype Ω).map (f ∘ e) = (PMF.uniformOfFintype Ω).map f := by
  rw [← PMF.map_comp]
  congr 1
  ext ω
  simp only [PMF.map_apply, PMF.uniformOfFintype_apply]
  rw [tsum_eq_single (e.symm ω)]
  · simp
  · intro b hb; have : ω ≠ e b := fun h => hb (by simp [h]); simp [this]

/-- The vanishing polynomial `∏_{i ∈ T} (1 - X / α i)`. -/
noncomputable def vanish {n : ℕ} (α : Fin n → ZMod p) (T : Finset (Fin n)) : (ZMod p)[X] :=
  ∏ i ∈ T, (C 1 - C (α i)⁻¹ * X)

lemma vanish_natDegree {n : ℕ} (α : Fin n → ZMod p) (T : Finset (Fin n)) :
    (vanish α T).natDegree ≤ T.card := by
  unfold vanish
  refine (natDegree_prod_le _ _).trans ?_
  have : ∀ i ∈ T, (C 1 - C (α i)⁻¹ * X).natDegree ≤ 1 := fun i _ =>
    (natDegree_sub_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans natDegree_X_le))
  calc ∑ i ∈ T, (C 1 - C (α i)⁻¹ * X).natDegree ≤ ∑ _i ∈ T, (1 : ℕ) :=
        Finset.sum_le_sum (f := fun i => (C 1 - C (α i)⁻¹ * X).natDegree) this
    _ = T.card := by simp

lemma vanish_eval_zero {n : ℕ} (α : Fin n → ZMod p) (T : Finset (Fin n)) :
    (vanish α T).eval 0 = 1 := by
  simp [vanish, eval_prod]

lemma vanish_eval_mem {n : ℕ} (α : Fin n → ZMod p) (h0 : ∀ i, α i ≠ 0) (T : Finset (Fin n))
    {i : Fin n} (hi : i ∈ T) : (vanish α T).eval (α i) = 0 := by
  rw [vanish, eval_prod]
  exact Finset.prod_eq_zero hi (by simp [h0 i])

/-- For `natDegree P ≤ t`, `P(x) = ∑_{j ≤ t} P_j x^j`. -/
lemma eval_eq_fin_sum (P : (ZMod p)[X]) {t : ℕ} (hP : P.natDegree ≤ t) (x : ZMod p) :
    P.eval x = ∑ j : Fin (t + 1), P.coeff j.val * x ^ j.val := by
  rw [eval_eq_sum_range' (n := t + 1) (by omega), Finset.sum_range]

lemma coeff_zero_eq {P : (ZMod p)[X]} : P.coeff 0 = P.eval 0 := coeff_zero_eq_eval_zero P

end CryptologyCity.VSS

namespace CryptologyCity.VSS
open Finset Polynomial
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime]

lemma poly_shift {t : ℕ} (s : ZMod p) (c : Fin t → ZMod p) (u : Fin (t + 1) → ZMod p)
    (x : ZMod p) :
    poly (s + u 0) (fun j => c j + u j.succ) x = poly s c x + ∑ j, u j * x ^ j.val := by
  rw [Fin.sum_univ_succ]
  simp only [poly, add_mul, Finset.sum_add_distrib, Fin.val_zero, pow_zero, mul_one,
    Fin.val_succ]
  ring

/-- Shift of coins as an equivalence. -/
def shiftEquiv {t : ℕ} (u : Fin (t + 1) → ZMod p) (u' : Fin (t + 1) → ZMod p) :
    PedersenCoins p t ≃ PedersenCoins p t where
  toFun r := (fun j => r.1 j + u j.succ, fun j => r.2 j + u' j)
  invFun r := (fun j => r.1 j - u j.succ, fun j => r.2 j - u' j)
  left_inv r := by ext <;> simp
  right_inv r := by ext <;> simp

end CryptologyCity.VSS


namespace CryptologyCity.VSS
open Finset Polynomial
set_option linter.unusedSectionVars false

theorem pedersen_hiding' {G : Type*} [Group G] {p : ℕ} [Fact p.Prime] (g h : G)
    (hg : IsCyclicGroupOfOrder g p) (hh : h ≠ 1) {n t : ℕ} (α : Fin n → ZMod p)
    (hα : Function.Injective α) (h0 : ∀ i, α i ≠ 0) (T : Finset (Fin n)) (hT : T.card ≤ t)
    (s₀ s₁ : ZMod p) :
    (pedersenVSSView g h α T s₀ : PMF ((Fin (t + 1) → G) × (T → ZMod p × ZMod p))) =
      pedersenVSSView g h α T s₁ := by
  obtain ⟨z, rfl⟩ := exists_log hg h
  have hz : z ≠ 0 := by rintro rfl; exact hh (by simp)
  set D := vanish α T
  have hD : D.natDegree ≤ t := (vanish_natDegree α T).trans hT
  have hD0 : D.coeff 0 = 1 := by rw [coeff_zero_eq]; exact vanish_eval_zero α T
  set d := s₀ - s₁
  let u : Fin (t + 1) → ZMod p := fun j => -d * D.coeff j.val
  let u' : Fin (t + 1) → ZMod p := fun j => d * z⁻¹ * D.coeff j.val
  have hsum : ∀ (w : ZMod p) (x : ZMod p), ∑ j : Fin (t + 1), w * D.coeff j.val * x ^ j.val
      = w * D.eval x := by
    intro w x; rw [eval_eq_fin_sum D hD, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hs : s₁ = s₀ + u 0 := by simp [u, hD0, d]
  have key : (fun r => (pedersenVSSCommit g (g ^ z.val) s₁ r,
        fun i : T => pedersenVSSShare s₁ r (α i))) ∘ shiftEquiv u u' =
      fun r => (pedersenVSSCommit g (g ^ z.val) s₀ r, fun i : T => pedersenVSSShare s₀ r (α i)) := by
    funext r
    obtain ⟨a, b⟩ := r
    simp only [Function.comp, shiftEquiv, Equiv.coe_fn_mk]
    refine Prod.ext ?_ ?_
    · funext j
      simp only [pedersenVSSCommit, pedersen_eq hg]
      congr 2
      refine Fin.cases ?_ (fun k => ?_) j
      · simp only [Fin.cons_zero, hs, u, u', hD0]; field_simp; ring
      · simp only [Fin.cons_succ, u, u']; field_simp; ring
    · funext i
      have hi := vanish_eval_mem α h0 T i.2
      simp only [pedersenVSSShare]
      refine Prod.ext ?_ ?_
      · show poly s₁ (fun j => a j + u j.succ) (α i) = poly s₀ a (α i)
        rw [hs, poly_shift]
        simp only [u]
        rw [hsum, hi]; ring
      · show poly (b 0 + u' 0) (fun j => b j.succ + u' j.succ) (α i) = poly (b 0) (fun j => b j.succ) (α i)
        rw [poly_shift]
        simp only [u']
        rw [hsum, hi]; ring
  unfold pedersenVSSView
  rw [← key, uniform_map_equiv]

end CryptologyCity.VSS


namespace CryptologyCity.VSS
open Finset Polynomial
set_option linter.unusedSectionVars false

variable {p : ℕ} [Fact p.Prime]

lemma ePoly_coeff {t : ℕ} (e : Fin (t + 1) → ZMod p) (j : Fin (t + 1)) :
    (ePoly e).coeff j.val = e j := by
  simp only [ePoly, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb; rw [if_neg]; intro h; exact hb (Fin.ext h.symm)
  · simp

lemma ePoly_cons_eval {t : ℕ} (s : ZMod p) (c : Fin t → ZMod p) (x : ZMod p) :
    (ePoly (Fin.cons s c : Fin (t + 1) → ZMod p)).eval x = poly s c x := by
  rw [ePoly_eval, poly_eq_sum]

section
variable {n t : ℕ} (α : Fin n → ZMod p) (hα : Function.Injective α) (h0 : ∀ i, α i ≠ 0)
  (T : Finset (Fin n)) (hT : T.card = t)

/-- The interpolation nodes `{0} ∪ α(T)`. -/
abbrev nodes : Finset (ZMod p) := insert 0 (T.image α)

include hα h0 hT in
lemma nodes_card : (nodes α T).card = t + 1 := by
  rw [Finset.card_insert_of_notMem, Finset.card_image_of_injective _ hα, hT]
  simp only [Finset.mem_image, not_exists, not_and]
  intro i _ h; exact h0 i h

include hα h0 in
lemma interp_coeff (P : (ZMod p)[X]) (hP : P.degree < (nodes α T).card) (j : ℕ) :
    P.coeff j = P.eval 0 * (Lagrange.basis (nodes α T) id 0).coeff j +
      ∑ i : T, P.eval (α i) * (Lagrange.basis (nodes α T) id (α i)).coeff j := by
  have h := Lagrange.eq_interpolate (s := nodes α T) (v := id) (Set.injOn_id _) hP
  conv_lhs => rw [h]
  rw [Lagrange.interpolate_apply, finsetSum_coeff, Finset.sum_insert, Finset.sum_image,
    Finset.sum_coe_sort (s := T) (f := fun i =>
      P.eval (α i) * (Lagrange.basis (nodes α T) id (α i)).coeff j)]
  · simp [coeff_C_mul]
  · intro i _ k _ h; exact hα h
  · simp only [Finset.mem_image, not_exists, not_and]; intro i _ h; exact h0 i h

end

theorem feldman_hiding' {G : Type*} [Group G] (g : G)
    (hg : IsCyclicGroupOfOrder g p) {n t : ℕ} (α : Fin n → ZMod p)
    (hα : Function.Injective α) (h0 : ∀ i, α i ≠ 0) (T : Finset (Fin n)) (hT : T.card = t)
    (A : FeldmanAdversary G p t T) :
    feldmanRecoveryGame g α T A = dlogGame g p (feldmanToDLog g α T A) := by
  have hN := nodes_card α hα h0 T hT
  -- the share map
  let Φ : ZMod p × (Fin t → ZMod p) → ZMod p × (T → ZMod p) :=
    fun sc => (sc.1, fun i => poly sc.1 sc.2 (α i))
  have hdeg : ∀ e : Fin (t + 1) → ZMod p, (ePoly e).degree < (nodes α T).card := by
    intro e; rw [hN]; exact ePoly_degree_lt e
  have hinj : Function.Injective Φ := by
    rintro ⟨s, c⟩ ⟨s', c'⟩ h
    simp only [Φ, Prod.mk.injEq] at h
    obtain ⟨rfl, hu⟩ := h
    have hPQ : ePoly (Fin.cons s c : Fin (t + 1) → ZMod p) = ePoly (Fin.cons s c') := by
      refine eq_of_degree_sub_lt_of_eval_finset_eq (nodes α T) ?_ ?_
      · rw [hN]
        exact lt_of_le_of_lt (degree_sub_le _ _) (max_lt (ePoly_degree_lt _) (ePoly_degree_lt _))
      · intro x hx
        rw [Finset.mem_insert, Finset.mem_image] at hx
        rcases hx with rfl | ⟨i, hi, rfl⟩
        · rw [ePoly_eval_zero, ePoly_eval_zero]; rfl
        · rw [ePoly_cons_eval, ePoly_cons_eval]; exact congrFun hu ⟨i, hi⟩
    have : c = c' := by
      funext j
      have := congrArg (fun P => P.coeff j.succ.val) hPQ
      simp only [ePoly_coeff, Fin.cons_succ] at this
      exact this
    rw [this]
  have hbij : Function.Bijective Φ := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨hinj, ?_⟩
    simp [Fintype.card_prod, Fintype.card_fun, hT]
  let e := Equiv.ofBijective Φ hbij
  -- commitments are simulated exactly
  have hsim : ∀ sc : ZMod p × (Fin t → ZMod p),
      feldmanCommit g sc.1 sc.2 = feldmanSim g α T (g ^ sc.1.val) (Φ sc).2 := by
    rintro ⟨s, c⟩
    rw [feldmanCommit_eq]
    funext j
    simp only [feldmanSim, Φ]
    rw [gpow_mul hg, ← gpow_add hg]
    congr 2
    have := interp_coeff α hα h0 T (ePoly (Fin.cons s c : Fin (t + 1) → ZMod p))
      (hdeg _) j.val
    rw [ePoly_coeff, ePoly_eval_zero] at this
    rw [this]
    simp only [Fin.cons_zero, ePoly_cons_eval]
  let Gf : ZMod p × (T → ZMod p) → PMF Bool := fun x =>
    (A (feldmanSim g α T (g ^ x.1.val) x.2) x.2).bind fun s' => PMF.pure (decide (s' = x.1))
  have hL : feldmanRecoveryGame g α T A =
      (PMF.uniformOfFintype (ZMod p × (Fin t → ZMod p))).bind (Gf ∘ e) := by
    unfold feldmanRecoveryGame
    congr 1; funext sc
    simp only [Function.comp, e, Equiv.ofBijective_apply, Gf]
    rw [hsim sc]
  rw [hL, ← PMF.bind_map, uniform_map_equiv']
  unfold dlogGame feldmanToDLog
  simp only [PMF.bind_bind]
  rw [uniform_bind_bind]

end CryptologyCity.VSS


namespace CryptologyCity.VSS

theorem main' {G : Type*} [Group G] [Fintype G] [DecidableEq G] {p : ℕ} [Fact p.Prime]
    (g : G) (hg : IsCyclicGroupOfOrder g p) {n t : ℕ} (α : Fin n → ZMod p)
    (hα : Function.Injective α) (h0 : ∀ i, α i ≠ 0) :
    (∀ (h : G), h ≠ 1 → ∀ (T : Finset (Fin n)), T.card ≤ t → ∀ s₀ s₁ : ZMod p,
      (pedersenVSSView g h α T s₀ : PMF ((Fin (t + 1) → G) × (T → ZMod p × ZMod p))) =
        pedersenVSSView g h α T s₁) ∧
    (∀ A : CheatingDealer G p t n,
      vssBindingGame g α A true ≤
        dlogAdv g p (fun X => if X = 1 then PMF.pure 0 else
          (dealerToBinding α A X).map fun out =>
            (out.2.1.1 - out.2.2.1) * (out.2.2.2 - out.2.1.2)⁻¹)) :=
  ⟨fun h hh T hT s₀ s₁ => pedersen_hiding' g h hg hh α hα h0 T hT s₀ s₁,
    fun A => (pedersen_binding' g hg α hα A).trans
      (CryptologyCity.pedersen_binding g p hg (dealerToBinding α A))⟩

end CryptologyCity.VSS

open CryptologyCity CryptologyCity.VSS in
theorem solution {G : Type*} [Group G] [Fintype G] [DecidableEq G] {p : ℕ} [Fact p.Prime]
    (g : G) (hg : IsCyclicGroupOfOrder g p) {n t : ℕ} (α : Fin n → ZMod p)
    (hα : Function.Injective α) (h0 : ∀ i, α i ≠ 0) :
    (∀ (h : G), h ≠ 1 → ∀ (T : Finset (Fin n)), T.card ≤ t → ∀ s₀ s₁ : ZMod p,
      (pedersenVSSView g h α T s₀ : PMF ((Fin (t + 1) → G) × (T → ZMod p × ZMod p))) =
        pedersenVSSView g h α T s₁) ∧
    (∀ A : CheatingDealer G p t n,
      vssBindingGame g α A true ≤
        dlogAdv g p (fun X => if X = 1 then PMF.pure 0 else
          (dealerToBinding α A X).map fun out =>
            (out.2.1.1 - out.2.2.1) * (out.2.2.2 - out.2.1.2)⁻¹)) := by
  apply main' <;> assumption
