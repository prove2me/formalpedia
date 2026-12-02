-- Prove2me | solution 1 for PCNonBool.lemma_5_9
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T03:17:30.256295+00:00
-- url     : https://prove2.me/submissions/fb63502d-fdb0-4803-a916-ed5364596bbf

import Mathlib
import Definitions.hex_39.hex_3a.Def_PCNonBool_redPM
import Definitions.hex_5a.hex_89.Def_PCNonBool_restrict
import Definitions.hex_f3.hex_f1.Def_PCNonBool_BipGraph
import Definitions.hex_40.hex_a0.Def_PCNonBool_Var
import Definitions.hex_02.hex_29.Def_PCNonBool_IsDerivation
import Definitions.hex_4c.hex_a8.Def_PCNonBool_pigeonSplit
import Definitions.hex_78.hex_0a.Def_PCNonBool_splitSet
import Definitions.hex_b8.hex_8f.Def_PCNonBool_splitSeq

section
namespace PCNonBool.Dev.Red

open MvPolynomial

variable {σ F : Type*} [Field F]

theorem redPM_monomial (m : σ →₀ ℕ) (a : F) :
    redPM (monomial m a) = monomial (m.mapRange (fun k : ℕ => k % 2) (by simp)) a := by
  have h : monomial m a = a • (monomial m (1 : F)) := by simp [MvPolynomial.smul_monomial]
  rw [h, map_smul]
  have h2 : redPM (monomial m (1:F)) = monomial (m.mapRange (fun k : ℕ => k % 2) (by simp)) 1 := by
    have := (MvPolynomial.basisMonomials σ F).constr_basis F
      (fun m => MvPolynomial.monomial (m.mapRange (fun k : ℕ => k % 2) (by simp)) (1 : F)) m
    simpa [redPM] using this
  rw [h2]; simp [MvPolynomial.smul_monomial]

theorem redPM_idem (p : MvPolynomial σ F) : redPM (redPM p) = redPM p := by
  have : (redPM (σ := σ) (F := F)) ∘ₗ redPM = redPM := by
    apply (MvPolynomial.basisMonomials σ F).ext
    intro m
    simp only [LinearMap.comp_apply, MvPolynomial.coe_basisMonomials]
    rw [redPM_monomial, redPM_monomial]
    have : (m.mapRange (fun k : ℕ => k % 2) (by simp)).mapRange (fun k : ℕ => k % 2) (by simp) =
        m.mapRange (fun k : ℕ => k % 2) (by simp) := by
      ext v; simp [Nat.mod_mod]
    rw [this]
  exact congrArg (fun f => f p) this

variable (ρ : σ → Option F)

noncomputable def sgn [DecidableEq σ] (m : σ →₀ ℕ) : F :=
  m.prod (fun v k => (ρ v).elim 1 (fun a => a ^ k))

theorem restrict_monomial [DecidableEq σ] (m : σ →₀ ℕ) :
    restrict ρ (monomial m (1:F)) =
      monomial (m.filter (fun v => ρ v = none)) (sgn ρ m) := by
  induction m using Finsupp.induction with
  | zero =>
    have : (0 : σ →₀ ℕ).filter (fun v => ρ v = none) = 0 := by ext v; simp [Finsupp.filter_apply]
    simp [sgn, this]
  | single_add i k m' hi hk ih =>
    have e1 : (monomial (Finsupp.single i k + m') (1:F)) =
        monomial (Finsupp.single i k) 1 * monomial m' 1 := by
      rw [MvPolynomial.monomial_mul]; simp
    rw [e1, map_mul, ih]
    have e2 : sgn ρ (Finsupp.single i k + m') = sgn ρ (Finsupp.single i k) * sgn ρ m' := by
      unfold sgn
      rw [Finsupp.prod_add_index']
      · intro a; cases ρ a <;> simp
      · intro a b1 b2; cases ρ a <;> simp [pow_add]
    rw [e2, Finsupp.filter_add]
    have hs : restrict ρ (monomial (Finsupp.single i k) (1:F)) =
        monomial ((Finsupp.single i k).filter (fun v => ρ v = none)) (sgn ρ (Finsupp.single i k)) := by
      unfold sgn restrict
      rw [MvPolynomial.aeval_monomial]
      rw [Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by cases ρ i <;> simp)]
      cases h : ρ i with
      | none =>
        have : (Finsupp.single i k).filter (fun v => ρ v = none) = Finsupp.single i k := by
          ext v; by_cases hv : v = i
          · subst hv; simp [Finsupp.filter_apply, h]
          · simp [Finsupp.filter_apply, Finsupp.single_apply, Ne.symm hv]
        rw [this]; simp [h, MvPolynomial.X_pow_eq_monomial]
      | some a =>
        have : (Finsupp.single i k).filter (fun v => ρ v = none) = 0 := by
          ext v; by_cases hv : v = i
          · subst hv; simp [Finsupp.filter_apply, h]
          · simp [Finsupp.filter_apply, Finsupp.single_apply, Ne.symm hv]
        rw [this]; simp [h]
    rw [hs, MvPolynomial.monomial_mul]

theorem redPM_restrict [DecidableEq σ] (hρ : ∀ v a, ρ v = some a → a * a = 1) (p : MvPolynomial σ F) :
    redPM (restrict ρ p) = restrict ρ (redPM p) := by
  have : (redPM (σ := σ) (F := F)) ∘ₗ (restrict ρ).toLinearMap =
      (restrict ρ).toLinearMap ∘ₗ redPM := by
    apply (MvPolynomial.basisMonomials σ F).ext
    intro m
    simp only [LinearMap.comp_apply, MvPolynomial.coe_basisMonomials, AlgHom.toLinearMap_apply]
    rw [restrict_monomial, redPM_monomial, redPM_monomial, restrict_monomial]
    have e1 : (m.filter (fun v => ρ v = none)).mapRange (fun k : ℕ => k % 2) (by simp) =
        (m.mapRange (fun k : ℕ => k % 2) (by simp)).filter (fun v => ρ v = none) := by
      ext v; simp [Finsupp.filter_apply]; split_ifs <;> simp
    rw [e1]
    congr 1
    unfold sgn
    rw [Finsupp.prod_mapRange_index (by intro a; cases ρ a <;> simp)]
    apply Finsupp.prod_congr
    intro v _
    cases h : ρ v with
    | none => simp
    | some a =>
      have ha := hρ v a h
      show a ^ m v = a ^ (m v % 2)
      conv_lhs => rw [← Nat.div_add_mod (m v) 2, pow_add, pow_mul, sq]
      rw [ha, one_pow, one_mul]
  exact congrArg (fun f => f p) this

end PCNonBool.Dev.Red
end

section
namespace PCNonBool.Dev.L59

open MvPolynomial

theorem isDeriv_iff {σ F : Type*} [Field F] (red : MvPolynomial σ F →ₗ[F] MvPolynomial σ F)
    (P : Set (MvPolynomial σ F)) (π : List (MvPolynomial σ F)) :
    IsDerivation red P π ↔ ∀ k, k < π.length →
      ((∃ a ∈ P, ∃ c : F, π.getD k 0 = c • red a) ∨
       (∃ i j, i < k ∧ j < k ∧ ∃ α β : F, π.getD k 0 = α • π.getD i 0 + β • π.getD j 0) ∨
       (∃ i, i < k ∧ ∃ v, π.getD k 0 = red (X v * π.getD i 0))) := by
  unfold IsDerivation
  refine forall_congr' (fun k => forall_congr' (fun hk => ?_))
  have hg : ∀ i (hi : i < k), π.getD i 0 = π[i]'(hi.trans hk) := fun i hi =>
    List.getD_eq_getElem _ _ _
  have hk' : π.getD k 0 = π[k]'hk := List.getD_eq_getElem _ _ _
  rw [hk']
  constructor
  · rintro (h | ⟨i, j, hi, hj, α, β, h⟩ | ⟨i, hi, v, h⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨i, j, hi, hj, α, β, by rw [hg i hi, hg j hj]; exact h⟩)
    · exact Or.inr (Or.inr ⟨i, hi, v, by rw [hg i hi]; exact h⟩)
  · rintro (h | ⟨i, j, hi, hj, α, β, h⟩ | ⟨i, hi, v, h⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨i, j, hi, hj, α, β, by rw [← hg i hi, ← hg j hj]; exact h⟩)
    · exact Or.inr (Or.inr ⟨i, hi, v, by rw [← hg i hi]; exact h⟩)

theorem deriv_reduced {σ F : Type*} [Field F] {P : Set (MvPolynomial σ F)} {π : List (MvPolynomial σ F)}
    (h : IsDerivation redPM P π) : ∀ k, k < π.length → redPM (π.getD k 0) = π.getD k 0 := by
  rw [isDeriv_iff] at h
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    rcases h k hk with ⟨a, _, c, e⟩ | ⟨i, j, hi, hj, α, β, e⟩ | ⟨i, hi, v, e⟩
    · rw [e, map_smul, Dev.Red.redPM_idem]
    · rw [e, map_add, map_smul, map_smul, ih i hi (hi.trans hk), ih j hj (hj.trans hk)]
    · rw [e, Dev.Red.redPM_idem]

theorem flat_len {α : Type*} (x y : α → α) (L : List α) :
    (L.flatMap (fun p => [x p, y p])).length = 2 * L.length := by
  induction L with
  | nil => simp
  | cons a L ih => simp [List.flatMap_cons, ih]; omega

theorem flat_getD {α : Type*} [Inhabited α] (x y : α → α) (L : List α) (k : ℕ) (hk : k < L.length) :
    (L.flatMap (fun p => [x p, y p])).getD (2 * k) default = x (L.getD k default) ∧
    (L.flatMap (fun p => [x p, y p])).getD (2 * k + 1) default = y (L.getD k default) := by
  induction L generalizing k with
  | nil => simp at hk
  | cons a L ih =>
    cases k with
    | zero => simp [List.flatMap_cons]
    | succ k =>
      have hk' : k < L.length := by simpa using hk
      obtain ⟨h1, h2⟩ := ih k hk'
      have e1 : 2 * (k + 1) = 2 + 2 * k := by ring
      have e2 : 2 * (k + 1) + 1 = 2 + (2 * k + 1) := by ring
      constructor
      · rw [e1, List.flatMap_cons]
        simp only [List.getD_eq_getElem?_getD] at h1 ⊢
        rw [List.getElem?_append_right (by simp)]
        simpa using h1
      · rw [e2, List.flatMap_cons]
        simp only [List.getD_eq_getElem?_getD] at h2 ⊢
        rw [List.getElem?_append_right (by simp)]
        simpa using h2

section split

variable {F : Type*} [Field F] {U V : Type*} [DecidableEq U] [DecidableEq V]
  (G : BipGraph U V) (i : U) (j j' : V)

noncomputable def ra : Var G → Option F := fun e =>
  if e.1 = (i, j) then some (-1) else if e.1 = (i, j') then some 1 else none
noncomputable def rb : Var G → Option F := fun e =>
  if e.1 = (i, j) then some 1 else if e.1 = (i, j') then some (-1) else none

noncomputable def T1 (p : MvPolynomial (Var G) F) : MvPolynomial (Var G) F :=
  (pigeonSplit G i j j' p).1
noncomputable def T2 (p : MvPolynomial (Var G) F) : MvPolynomial (Var G) F :=
  (pigeonSplit G i j j' p).2

theorem T1_eq (p : MvPolynomial (Var G) F) :
    T1 G i j j' p = (2 : F)⁻¹ • (restrict (ra G i j j') p + restrict (rb G i j j') p) := rfl
theorem T2_eq (p : MvPolynomial (Var G) F) :
    T2 G i j j' p = (2 : F)⁻¹ • (restrict (ra G i j j') p - restrict (rb G i j j') p) := rfl

theorem ra_sq : ∀ (v : Var G) (a : F), ra G i j j' v = some a → a * a = 1 := by
  intro v a h; unfold ra at h; split_ifs at h <;> (cases h; try norm_num)
theorem rb_sq : ∀ (v : Var G) (a : F), rb G i j j' v = some a → a * a = 1 := by
  intro v a h; unfold rb at h; split_ifs at h <;> (cases h; try norm_num)

theorem T1_lin (α β : F) (q r : MvPolynomial (Var G) F) :
    T1 G i j j' (α • q + β • r) = α • T1 G i j j' q + β • T1 G i j j' r := by
  simp only [T1_eq, map_add, map_smul, smul_add]; module
theorem T2_lin (α β : F) (q r : MvPolynomial (Var G) F) :
    T2 G i j j' (α • q + β • r) = α • T2 G i j j' q + β • T2 G i j j' r := by
  simp only [T2_eq, map_add, map_smul, smul_add, smul_sub]; module

theorem T1_red (p : MvPolynomial (Var G) F) :
    redPM (T1 G i j j' p) = T1 G i j j' (redPM p) := by
  classical
  simp only [T1_eq, map_smul, map_add, Dev.Red.redPM_restrict _ (ra_sq G i j j'),
    Dev.Red.redPM_restrict _ (rb_sq G i j j')]
theorem T2_red (p : MvPolynomial (Var G) F) :
    redPM (T2 G i j j' p) = T2 G i j j' (redPM p) := by
  classical
  simp only [T2_eq, map_smul, map_sub, Dev.Red.redPM_restrict _ (ra_sq G i j j'),
    Dev.Red.redPM_restrict _ (rb_sq G i j j')]

theorem restrict_X' (ρ : Var G → Option F) (v : Var G) :
    restrict ρ (X v) = match ρ v with | some a => C a | none => X v := by
  cases h : ρ v <;> simp [restrict, h]

theorem T_mul_1 (hjj : j ≠ j') (v : Var G) (hv : v.1 = (i, j)) (q : MvPolynomial (Var G) F) :
    T1 G i j j' (X v * q) = -T2 G i j j' q ∧ T2 G i j j' (X v * q) = -T1 G i j j' q := by
  have ha : ra (F := F) G i j j' v = some (-1) := by simp [ra, hv]
  have hb : rb (F := F) G i j j' v = some 1 := by simp [rb, hv]
  simp only [T1_eq, T2_eq, map_mul, restrict_X', ha, hb]
  constructor <;> simp [smul_add, smul_sub, ← MvPolynomial.C_mul'] <;> module

theorem T_mul_2 (hjj : j ≠ j') (v : Var G) (hv : v.1 = (i, j')) (q : MvPolynomial (Var G) F) :
    T1 G i j j' (X v * q) = T2 G i j j' q ∧ T2 G i j j' (X v * q) = T1 G i j j' q := by
  have hv' : v.1 ≠ (i, j) := by rw [hv]; simpa using hjj.symm
  have ha : ra (F := F) G i j j' v = some 1 := by simp [ra, hv, hv', hjj.symm]
  have hb : rb (F := F) G i j j' v = some (-1) := by simp [rb, hv, hv', hjj.symm]
  simp only [T1_eq, T2_eq, map_mul, restrict_X', ha, hb]
  constructor <;> simp [smul_add, smul_sub, ← MvPolynomial.C_mul'] <;> module

theorem T_mul_3 (v : Var G) (hv1 : v.1 ≠ (i, j)) (hv2 : v.1 ≠ (i, j')) (q : MvPolynomial (Var G) F) :
    T1 G i j j' (X v * q) = X v * T1 G i j j' q ∧ T2 G i j j' (X v * q) = X v * T2 G i j j' q := by
  have ha : ra (F := F) G i j j' v = none := by simp [ra, hv1, hv2]
  have hb : rb (F := F) G i j j' v = none := by simp [rb, hv1, hv2]
  simp only [T1_eq, T2_eq, map_mul, restrict_X', ha, hb]
  constructor <;> simp [mul_add, mul_sub, Algebra.smul_def] <;> ring

noncomputable def Tr (b : Bool) (p : MvPolynomial (Var G) F) : MvPolynomial (Var G) F :=
  if b then T2 G i j j' p else T1 G i j j' p

theorem Tr_lin (b : Bool) (α β : F) (q r : MvPolynomial (Var G) F) :
    Tr G i j j' b (α • q + β • r) = α • Tr G i j j' b q + β • Tr G i j j' b r := by
  cases b <;> simp [Tr, T1_lin, T2_lin]

theorem Tr_smul (b : Bool) (c : F) (q : MvPolynomial (Var G) F) :
    Tr G i j j' b (c • q) = c • Tr G i j j' b q := by
  have := Tr_lin G i j j' b c 0 q 0
  simpa using this

theorem Tr_red (b : Bool) (p : MvPolynomial (Var G) F) :
    redPM (Tr G i j j' b p) = Tr G i j j' b (redPM p) := by
  cases b <;> simp [Tr, T1_red, T2_red]

theorem Tr_mul_1 (hjj : j ≠ j') (v : Var G) (hv : v.1 = (i, j)) (b : Bool) (q : MvPolynomial (Var G) F) :
    Tr G i j j' b (X v * q) = -Tr G i j j' (!b) q := by
  cases b <;> simp [Tr, (T_mul_1 G i j j' hjj v hv q).1, (T_mul_1 G i j j' hjj v hv q).2]

theorem Tr_mul_2 (hjj : j ≠ j') (v : Var G) (hv : v.1 = (i, j')) (b : Bool) (q : MvPolynomial (Var G) F) :
    Tr G i j j' b (X v * q) = Tr G i j j' (!b) q := by
  cases b <;> simp [Tr, (T_mul_2 G i j j' hjj v hv q).1, (T_mul_2 G i j j' hjj v hv q).2]

theorem Tr_mul_3 (v : Var G) (hv1 : v.1 ≠ (i, j)) (hv2 : v.1 ≠ (i, j')) (b : Bool)
    (q : MvPolynomial (Var G) F) :
    Tr G i j j' b (X v * q) = X v * Tr G i j j' b q := by
  cases b <;> simp [Tr, (T_mul_3 G i j j' v hv1 hv2 q).1, (T_mul_3 G i j j' v hv1 hv2 q).2]

end split

end PCNonBool.Dev.L59

namespace PCNonBool

open Dev.L59 in
theorem chk_lemma_5_9 {F : Type*} [Field F] {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V] (hF : ringChar F ≠ 2)
    (G : BipGraph U V) (P : Set (MvPolynomial (Var G) F)) (π : List (MvPolynomial (Var G) F))
    (hπ : IsDerivation redPM P π) (i : U) (j j' : V) (hj : G.Adj i j) (hj' : G.Adj i j')
    (hjj : j ≠ j') :
    IsDerivation redPM (splitSet G i j j' P) (splitSeq G i j j' π) := by
  have hred := deriv_reduced hπ
  rw [isDeriv_iff] at hπ ⊢
  letI : Inhabited (MvPolynomial (Var G) F) := ⟨0⟩
  have hL : splitSeq G i j j' π = π.flatMap (fun p => [T1 G i j j' p, T2 G i j j' p]) := rfl
  have hlen := flat_len (T1 G i j j') (T2 G i j j') π
  have hidx : ∀ (b : Bool) (k : ℕ), k < π.length →
      (splitSeq G i j j' π).getD (2 * k + b.toNat) 0 = Tr G i j j' b (π.getD k 0) := by
    intro b k hk
    obtain ⟨h1, h2⟩ := flat_getD (T1 G i j j') (T2 G i j j') π k hk
    rw [hL]
    cases b
    · simpa [Tr, show (default : MvPolynomial (Var G) F) = 0 from rfl] using h1
    · simpa [Tr, show (default : MvPolynomial (Var G) F) = 0 from rfl] using h2
  intro n hn
  rw [hL, hlen] at hn
  obtain ⟨k, b, rfl⟩ : ∃ k, ∃ b : Bool, n = 2 * k + b.toNat := by
    refine ⟨n / 2, decide (n % 2 = 1), ?_⟩
    by_cases h : n % 2 = 1 <;> simp [h] <;> omega
  have hk : k < π.length := by cases b <;> simp at hn <;> omega
  have hlt : ∀ i0, i0 < k → 2 * i0 + b.toNat < 2 * k + b.toNat := fun i0 h => by omega
  rw [hidx b k hk]
  rcases hπ k hk with ⟨a, ha, c, e⟩ | ⟨i0, j0, hi0, hj0, α, β, e⟩ | ⟨i0, hi0, v, e⟩
  · left
    refine ⟨Tr G i j j' b a, ?_, c, ?_⟩
    · unfold splitSet
      simp only [Set.mem_iUnion]
      refine ⟨a, ha, ?_⟩
      cases b <;> simp [Tr, T1, T2]
    · rw [e, Tr_smul, ← Tr_red]
  · right; left
    refine ⟨2 * i0 + b.toNat, 2 * j0 + b.toNat, hlt i0 hi0, hlt j0 hj0, α, β, ?_⟩
    rw [hidx b i0 (hi0.trans hk), hidx b j0 (hj0.trans hk), e, Tr_lin]
  · have hq := hred i0 (hi0.trans hk)
    have hlt' : ∀ b' : Bool, 2 * i0 + b'.toNat < 2 * k + b.toNat := fun b' => by
      cases b' <;> cases b <;> simp <;> omega
    have hb' := hidx (!b) i0 (hi0.trans hk)
    have key : Tr G i j j' b (π.getD k 0) = redPM (Tr G i j j' b (MvPolynomial.X v * π.getD i0 0)) := by
      rw [e, Tr_red]
    by_cases h1 : v.1 = (i, j)
    · right; left
      refine ⟨2 * i0 + (!b).toNat, 2 * i0 + (!b).toNat, hlt' _, hlt' _, -1, 0, ?_⟩
      rw [key, Tr_mul_1 G i j j' hjj v h1, hb', map_neg, Tr_red, hq]
      simp
    · by_cases h2 : v.1 = (i, j')
      · right; left
        refine ⟨2 * i0 + (!b).toNat, 2 * i0 + (!b).toNat, hlt' _, hlt' _, 1, 0, ?_⟩
        rw [key, Tr_mul_2 G i j j' hjj v h2, hb', Tr_red, hq]
        simp
      · right; right
        refine ⟨2 * i0 + b.toNat, hlt' _, v, ?_⟩
        rw [key, Tr_mul_3 G i j j' v h1 h2, hidx b i0 (hi0.trans hk)]

end PCNonBool
end

theorem solution : type_of% @PCNonBool.chk_lemma_5_9 := @PCNonBool.chk_lemma_5_9
