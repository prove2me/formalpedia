-- Prove2me | solution 1 for F3SubsetSum.Supplement.theorem_1_11
-- status  : ACCEPTED   (prove)
-- author  : @Robin Kothari
-- created : 2026-12-09T04:54:22.669529+00:00
-- url     : https://prove2.me/submissions/549fd3b4-a928-4bbd-8697-63c3682b6d2d

import Mathlib
import Definitions.hex_08.hex_69.Def_HMBinPacking_OutputsWithin
import Definitions.hex_cb.hex_14.Def_F3SubsetSum_MachineCodes
import Definitions.hex_62.hex_a6.Def_F3SubsetSum_Supplement_SubsetSumQ
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime

set_option autoImplicit false

namespace T11A

/-! ## A1. Directed Matrix-Tree Theorem -/

section MatrixTree

variable {V : Type*} [Fintype V] [DecidableEq V] (rt : V)

abbrev U (rt : V) := {v : V // v ≠ rt}

def stepFn (E : U rt → V) (x : V) : V :=
  if h : x = rt then rt else E ⟨x, h⟩

def IsRootedTree (E : U rt → V) : Prop :=
  ∀ v : U rt, (stepFn rt E)^[Fintype.card (U rt)] v.1 = rt

def NoSelfLoop (E : U rt → V) : Prop :=
  ∀ v : U rt, E v ≠ v.1

def laplacian {R : Type*} [CommRing R] (c : V → V → R) : Matrix (U rt) (U rt) R :=
  fun v u => if v = u then ∑ z ∈ Finset.univ.erase v.1, c v.1 z else -c v.1 u.1

def Compat (E : U rt → V) (σ : Equiv.Perm (U rt)) : Prop :=
  NoSelfLoop rt E ∧ ∀ v : U rt, σ v ≠ v → E v = (σ v).1

instance (E : U rt → V) : DecidablePred (Compat rt E) :=
  fun σ => inferInstanceAs (Decidable ((∀ v, E v ≠ v.1) ∧ ∀ v, σ v ≠ v → E v = (σ v).1))

instance : DecidablePred (IsRootedTree rt) :=
  fun E => inferInstanceAs (Decidable (∀ v : U rt, (stepFn rt E)^[Fintype.card (U rt)] v.1 = rt))

omit [Fintype V] in
theorem stepFn_iterate_rt (E : U rt → V) (k : ℕ) : (stepFn rt E)^[k] rt = rt := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    simp [stepFn, ih]

omit [Fintype V] in
theorem stepFn_eq_rt_of_le (E : U rt → V) {x : V} {k m : ℕ} (hkm : k ≤ m)
    (hk : (stepFn rt E)^[k] x = rt) : (stepFn rt E)^[m] x = rt := by
  have hm : m = (m - k) + k := by omega
  rw [hm, Function.iterate_add_apply, hk, stepFn_iterate_rt]

theorem isRootedTree_noSelfLoop {E : U rt → V} (hE : IsRootedTree rt E) : NoSelfLoop rt E := by
  intro v hv
  have hstep : ∀ k : ℕ, (stepFn rt E)^[k] v.1 = v.1 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      simp [stepFn, v.2, hv]
  have hrt := hE v
  rw [hstep] at hrt
  exact v.2 hrt

theorem compat_of_isRootedTree {E : U rt → V} (hE : IsRootedTree rt E)
    {σ : Equiv.Perm (U rt)} (hσ : Compat rt E σ) : σ = 1 := by
  refine Equiv.ext fun v => ?_
  by_contra hne
  have hmove : ∀ k : ℕ, σ (σ^[k] v) ≠ σ^[k] v := by
    intro k
    induction k with
    | zero => exact hne
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      intro heq
      exact ih (σ.injective heq)
  have hwalk : ∀ k : ℕ, (stepFn rt E)^[k] v.1 = (σ^[k] v).1 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
      simp only [stepFn, (σ^[k] v).2, ↓reduceDIte]
      exact hσ.2 (σ^[k] v) (hmove k)
  have hrt := hE v
  rw [hwalk] at hrt
  exact (σ^[Fintype.card (U rt)] v).2 hrt

theorem exists_cycle_of_not_isRootedTree {E : U rt → V} (hloop : NoSelfLoop rt E)
    (hnot : ¬ IsRootedTree rt E) :
    ∃ L : List (U rt), L.Nodup ∧ 2 ≤ L.length ∧
      ∀ i : ℕ, ∀ hi : i < L.length, E L[i] = L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega)) := by
  simp only [IsRootedTree, not_forall] at hnot
  obtain ⟨u₀, hu₀⟩ := hnot
  set N := Fintype.card (U rt)
  have hne_rt : ∀ k : ℕ, k ≤ N → (stepFn rt E)^[k] u₀.1 ≠ rt := by
    intro k hk hrt
    exact hu₀ (stepFn_eq_rt_of_le rt E hk hrt)
  let seq : Fin (N + 1) → U rt := fun k => ⟨(stepFn rt E)^[k.1] u₀.1, hne_rt k.1 (Nat.lt_succ_iff.1 k.2)⟩
  have hcard : Fintype.card (U rt) < Fintype.card (Fin (N + 1)) := by simp [N]
  obtain ⟨i, j, hij, hseq⟩ := Fintype.exists_ne_map_eq_of_card_lt seq hcard
  have hlt : i.1 < j.1 ∨ j.1 < i.1 := Nat.lt_or_gt.1 (Fin.val_ne_of_ne hij)
  have hex_per : ∃ (w : U rt) (p : ℕ), 0 < p ∧ (stepFn rt E)^[p] w.1 = w.1 := by
    rcases hlt with h | h
    · refine ⟨seq i, j.1 - i.1, by omega, ?_⟩
      have heq : (stepFn rt E)^[j.1] u₀.1 = (stepFn rt E)^[i.1] u₀.1 := by
        simpa [seq] using congrArg Subtype.val hseq.symm
      rw [show j.1 = (j.1 - i.1) + i.1 by omega, Function.iterate_add_apply] at heq
      exact heq
    · refine ⟨seq j, i.1 - j.1, by omega, ?_⟩
      have heq : (stepFn rt E)^[i.1] u₀.1 = (stepFn rt E)^[j.1] u₀.1 := by
        simpa [seq] using congrArg Subtype.val hseq
      rw [show i.1 = (i.1 - j.1) + j.1 by omega, Function.iterate_add_apply] at heq
      exact heq
  obtain ⟨w, p, hp0, hp⟩ := hex_per
  classical
  have hex_nat : ∃ m : ℕ, 0 < m ∧ (stepFn rt E)^[m] w.1 = w.1 := ⟨p, hp0, hp⟩
  let r := Nat.find hex_nat
  have hr_spec : 0 < r ∧ (stepFn rt E)^[r] w.1 = w.1 := Nat.find_spec hex_nat
  have hr_min : ∀ m, m < r → ¬ (0 < m ∧ (stepFn rt E)^[m] w.1 = w.1) :=
    fun m hm => Nat.find_min hex_nat hm
  have hr2 : 2 ≤ r := by
    rcases Nat.lt_trichotomy r 1 with h0 | h1 | h2
    · omega
    · exfalso
      have h1' := hr_spec.2
      rw [h1, Function.iterate_one] at h1'
      simp only [stepFn, w.2, ↓reduceDIte] at h1'
      exact hloop w h1'
    · exact h2
  have h_ne_rt : ∀ k : ℕ, (stepFn rt E)^[k] w.1 ≠ rt := by
    intro k hk
    have hmod : (stepFn rt E)^[(r - (k % r)) + k] w.1 = rt := by
      rw [Function.iterate_add_apply, hk, stepFn_iterate_rt]
    have hmul : (r - k % r) + k = (k / r + 1) * r := by
      have hdm := Nat.div_add_mod k r
      have hml := Nat.mod_lt k hr_spec.1
      rw [Nat.add_mul, one_mul, mul_comm (k / r) r]
      omega
    have hper : ∀ m : ℕ, (stepFn rt E)^[m * r] w.1 = w.1 := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [Nat.succ_mul, Nat.add_comm (m * r) r, Function.iterate_add_apply, ihm, hr_spec.2]
    rw [hmul, hper] at hmod
    exact w.2 hmod
  let f : ℕ → U rt := fun k => ⟨(stepFn rt E)^[k] w.1, h_ne_rt k⟩
  have hf_succ : ∀ k, (f (k + 1)).1 = E (f k) := by
    intro k
    simp only [f, Function.iterate_succ_apply', stepFn, (f k).2, ↓reduceDIte]
  have hf_per : f r = f 0 := Subtype.ext hr_spec.2
  let L : List (U rt) := (List.range r).map f
  refine ⟨L, ?_, by simp [L, hr2], ?_⟩
  · rw [List.nodup_map_iff_inj_on (List.nodup_range)]
    intro a ha b hb hab
    have ha' : a < r := by simpa using ha
    have hb' : b < r := by simpa using hb
    have haux : ∀ x y, x < r → y < r → f x = f y → x ≤ y → x = y := by
      intro x y hx hy hxy hle
      by_contra hne
      have hdiff : 0 < y - x ∧ y - x < r := ⟨by omega, by omega⟩
      have hiter : (stepFn rt E)^[y - x] (f x).1 = (f x).1 := by
        have hfy : (stepFn rt E)^[y] w.1 = (stepFn rt E)^[x] w.1 := congrArg Subtype.val hxy.symm
        rw [show y = (y - x) + x by omega, Function.iterate_add_apply] at hfy
        exact hfy
      have hback : (stepFn rt E)^[r - x] (f x).1 = w.1 := by
        have hrx : (stepFn rt E)^[(r - x) + x] w.1 = w.1 := by
          rw [show (r - x) + x = r by omega]; exact hr_spec.2
        rw [Function.iterate_add_apply] at hrx
        exact hrx
      have hper_w : (stepFn rt E)^[y - x] w.1 = w.1 := by
        rw [← hback, ← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, hiter, hback]
      exact hr_min (y - x) hdiff.2 ⟨hdiff.1, hper_w⟩
    rcases le_total a b with h | h
    · exact haux a b ha' hb' hab h
    · exact (haux b a hb' ha' hab.symm h).symm
  · intro i hi
    have hi' : i < r := by simpa [L] using hi
    have hmod_len : L.length = r := by simp [L]
    have hL_i : L[i] = f i := by simp only [L, List.getElem_map, List.getElem_range]
    have hi1 : (i + 1) % L.length < r := by rw [hmod_len]; exact Nat.mod_lt _ hr_spec.1
    have hL_next : L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega)) = f ((i + 1) % L.length) := by
      simp only [L, List.getElem_map, List.getElem_range]
    rw [hL_i, hL_next, hmod_len]
    by_cases hwrap : i + 1 < r
    · rw [Nat.mod_eq_of_lt hwrap, hf_succ]
    · have hir : i + 1 = r := by omega
      rw [hir, Nat.mod_self, ← hf_per, ← hir, hf_succ]

theorem compat_cycle_dichotomy {E : U rt → V} (_hcompat : NoSelfLoop rt E)
    (L : List (U rt)) (hnd : L.Nodup) (hlen : 2 ≤ L.length)
    (hcycle : ∀ i : ℕ, ∀ hi : i < L.length, E L[i] = L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega)))
    (σ : Equiv.Perm (U rt)) (hσ : Compat rt E σ) :
    (∀ v ∈ L, σ v = v) ∨ (∀ v ∈ L, σ v = L.formPerm v) := by
  by_cases hall : ∀ v ∈ L, σ v = v
  · exact Or.inl hall
  · right
    simp only [not_forall] at hall
    obtain ⟨v₀, hv₀_mem, hv₀_ne⟩ := hall
    obtain ⟨i₀, hi₀, rfl⟩ := List.mem_iff_getElem.1 hv₀_mem
    have hlen0 : 0 < L.length := by omega
    have hstep_all : ∀ k : ℕ, σ (L[(i₀ + k) % L.length]'(Nat.mod_lt _ hlen0)) =
        L[(i₀ + k + 1) % L.length]'(Nat.mod_lt _ hlen0) := by
      intro k
      induction k with
      | zero =>
        have h0 : L[(i₀ + 0) % L.length]'(Nat.mod_lt _ hlen0) = L[i₀] := by
          congr 1; simp [Nat.mod_eq_of_lt hi₀]
        have h1 : (i₀ + 0 + 1) % L.length = (i₀ + 1) % L.length := by simp
        apply Subtype.ext
        rw [h0]
        have hEq := hσ.2 L[i₀] hv₀_ne
        rw [← hEq, hcycle i₀ hi₀]
      | succ k ih =>
        set a := (i₀ + k) % L.length
        set b := (i₀ + k + 1) % L.length
        have ha : a < L.length := Nat.mod_lt _ hlen0
        have hb : b < L.length := Nat.mod_lt _ hlen0
        have hba : L[b] = L[(a + 1) % L.length]'(Nat.mod_lt _ hlen0) := by
          congr 1
          simp only [a, b, Nat.add_mod, Nat.mod_mod]
        have hne_ab : L[b] ≠ L[a] := by
          rw [hba, ← List.formPerm_apply_getElem L hnd a ha]
          exact (List.formPerm_apply_mem_ne_self_iff L hnd L[a] (List.getElem_mem ha)).2 hlen
        have hσb : σ L[b] ≠ L[b] := by
          intro hfix
          apply hne_ab
          apply σ.injective
          rw [hfix, ih]
        apply Subtype.ext
        have hEq := hσ.2 L[b] hσb
        have hsucc1 : (i₀ + (k + 1)) % L.length = b := by
          simp only [b, Nat.add_assoc]
        have hsucc2 : (i₀ + (k + 1) + 1) % L.length = (b + 1) % L.length := by
          rw [show i₀ + (k + 1) + 1 = (i₀ + k + 1) + 1 by ring]
          simp [b, Nat.add_mod]
        have hL1 : L[(i₀ + (k + 1)) % L.length]'(Nat.mod_lt _ hlen0) = L[b] := by congr 1
        have hL2 : L[(i₀ + (k + 1) + 1) % L.length]'(Nat.mod_lt _ hlen0) =
            L[(b + 1) % L.length]'(Nat.mod_lt _ hlen0) := by congr 1
        rw [hL1, hL2, ← hEq, hcycle b hb]
    intro v hv
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hv
    let k := (j + L.length - i₀) % L.length
    have hk_eq : (i₀ + k) % L.length = j := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have h1 : i₀ + (j + L.length - i₀) = j + L.length := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    have h_lhs : L[(i₀ + k) % L.length]'(Nat.mod_lt _ hlen0) = L[j] := by
      congr 1
    have hk1_eq : (i₀ + k + 1) % L.length = (j + 1) % L.length := by
      calc (i₀ + k + 1) % L.length = ((i₀ + k) % L.length + 1 % L.length) % L.length := Nat.add_mod _ _ _
        _ = (j + 1 % L.length) % L.length := by rw [hk_eq]
        _ = (j % L.length + 1 % L.length) % L.length := by rw [Nat.mod_eq_of_lt hj]
        _ = (j + 1) % L.length := (Nat.add_mod j 1 L.length).symm
    have h_rhs : L[(i₀ + k + 1) % L.length]'(Nat.mod_lt _ hlen0) =
        L[(j + 1) % L.length]'(Nat.mod_lt _ hlen0) := by
      congr 1
    have hres := hstep_all k
    rw [h_lhs, h_rhs] at hres
    rw [hres, List.formPerm_apply_getElem L hnd j hj]

theorem det_laplacian_eq_sum_rootedTrees {R : Type*} [CommRing R] (c : V → V → R) :
    (laplacian rt c).det = ∑ E ∈ Finset.univ.filter (IsRootedTree rt), ∏ v : U rt, c v.1 (E v) := by
  classical
  rw [← Matrix.det_transpose, Matrix.det_apply']
  let S : Equiv.Perm (U rt) → U rt → Finset V :=
    fun σ v => if σ v = v then Finset.univ.erase v.1 else {(σ v).1}
  have hrow : ∀ (σ : Equiv.Perm (U rt)) (v : U rt),
      (Matrix.transpose (laplacian rt c)) (σ v) v =
        ∑ z ∈ S σ v, (if σ v = v then c v.1 z else -c v.1 z) := by
    intro σ v
    by_cases h : σ v = v
    · simp only [Matrix.transpose_apply, laplacian, S, h, ↓reduceIte]
    · have h' : v ≠ σ v := fun heq => h heq.symm
      simp only [Matrix.transpose_apply, laplacian, S, h, h', ↓reduceIte, Finset.sum_singleton]
  have hprod : ∀ σ : Equiv.Perm (U rt),
      ∏ v : U rt, (Matrix.transpose (laplacian rt c)) (σ v) v =
        ∑ E ∈ Fintype.piFinset (S σ), ((-1 : R) ^ σ.support.card) * ∏ v : U rt, c v.1 (E v) := by
    intro σ
    simp_rw [hrow σ, Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun E _ => ?_
    have hterm : ∀ v : U rt, (if σ v = v then c v.1 (E v) else -c v.1 (E v)) =
        (if v ∈ σ.support then (-1 : R) else 1) * c v.1 (E v) := by
      intro v
      simp only [Equiv.Perm.mem_support, ne_eq]
      split_ifs <;> ring
    simp_rw [hterm, Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, one_pow, mul_one]
    congr 1
    exact congrArg Finset.card (by ext v; simp)
  have hmem_pi : ∀ (σ : Equiv.Perm (U rt)) (E : U rt → V),
      E ∈ Fintype.piFinset (S σ) ↔ Compat rt E σ := by
    intro σ E
    rw [Fintype.mem_piFinset]
    constructor
    · intro h
      refine ⟨fun v => ?_, fun v hv => ?_⟩
      · have hv' := h v
        simp only [S] at hv'
        split_ifs at hv' with hfix
        · exact (Finset.mem_erase.1 hv').1
        · rw [Finset.mem_singleton.1 hv']
          exact Subtype.coe_ne_coe.2 hfix
      · have hv' := h v
        simp only [S, if_neg hv, Finset.mem_singleton] at hv'
        exact hv'
    · intro ⟨hloop, hmv⟩ v
      simp only [S]
      split_ifs with hfix
      · exact Finset.mem_erase.2 ⟨hloop v, Finset.mem_univ _⟩
      · exact Finset.mem_singleton.2 (hmv v hfix)
  simp_rw [hprod]
  have hswap : (∑ σ : Equiv.Perm (U rt), ((Equiv.Perm.sign σ : ℤ) : R) *
      ∑ E ∈ Fintype.piFinset (S σ), (-1 : R) ^ σ.support.card * ∏ v : U rt, c v.1 (E v)) =
      ∑ E : U rt → V, (∑ σ ∈ Finset.univ.filter (Compat rt E),
        ((Equiv.Perm.sign σ : ℤ) : R) * (-1 : R) ^ σ.support.card) * ∏ v : U rt, c v.1 (E v) := by
    simp_rw [Finset.mul_sum]
    have hinner : ∀ σ : Equiv.Perm (U rt),
        (∑ E ∈ Fintype.piFinset (S σ), ((Equiv.Perm.sign σ : ℤ) : R) *
          ((-1 : R) ^ σ.support.card * ∏ v : U rt, c v.1 (E v))) =
        ∑ E : U rt → V, if Compat rt E σ then
          (((Equiv.Perm.sign σ : ℤ) : R) * (-1 : R) ^ σ.support.card) * ∏ v : U rt, c v.1 (E v) else 0 := by
      intro σ
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun E _ => by ring)
      ext E
      simp [hmem_pi]
    simp_rw [hinner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun E _ => ?_
    rw [Finset.sum_mul, Finset.sum_filter]
  rw [hswap]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (U rt → V)) (IsRootedTree rt)]
  have h_tree : ∑ E ∈ Finset.univ.filter (IsRootedTree rt),
      (∑ σ ∈ Finset.univ.filter (Compat rt E),
        ((Equiv.Perm.sign σ : ℤ) : R) * (-1 : R) ^ σ.support.card) * ∏ v : U rt, c v.1 (E v) =
      ∑ E ∈ Finset.univ.filter (IsRootedTree rt), ∏ v : U rt, c v.1 (E v) := by
    refine Finset.sum_congr rfl fun E hE => ?_
    rw [Finset.mem_filter] at hE
    have hfilt : Finset.univ.filter (Compat rt E) = {1} := by
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · exact compat_of_isRootedTree rt hE.2
      · rintro rfl
        exact ⟨isRootedTree_noSelfLoop rt hE.2, fun v hv => (hv rfl).elim⟩
    rw [hfilt, Finset.sum_singleton]
    simp
  have h_nontree : ∑ E ∈ Finset.univ.filter (fun E => ¬ IsRootedTree rt E),
      (∑ σ ∈ Finset.univ.filter (Compat rt E),
        ((Equiv.Perm.sign σ : ℤ) : R) * (-1 : R) ^ σ.support.card) * ∏ v : U rt, c v.1 (E v) = 0 := by
    apply Finset.sum_eq_zero
    intro E hE
    rw [Finset.mem_filter] at hE
    by_cases hloop : NoSelfLoop rt E
    · obtain ⟨L, hnd, hlen, hcycle⟩ := exists_cycle_of_not_isRootedTree rt hloop hE.2
      let γ : Equiv.Perm (U rt) := L.formPerm
      have hγ_cyc : γ.IsCycle := List.isCycle_formPerm hnd hlen
      have hγ_supp : γ.support = L.toFinset :=
        List.support_formPerm_of_nodup L hnd (fun x hx => by subst hx; simp at hlen)
      have hγ_sign : Equiv.Perm.sign γ = -(-1 : ℤˣ) ^ L.length := by
        rw [hγ_cyc.sign, hγ_supp, List.toFinset_card_of_nodup hnd]
      have hγ_ne1 : γ ≠ 1 := by
        intro h1
        have h0 : 0 < L.length := by omega
        have hmove := (List.formPerm_apply_mem_ne_self_iff L hnd L[0] (List.getElem_mem h0)).2 hlen
        exact hmove (by simp [γ, h1])
      have hγ_mem : ∀ v, v ∈ γ.support ↔ v ∈ L := by
        intro v; rw [hγ_supp, List.mem_toFinset]
      have hγ_apply_mem : ∀ {v}, v ∈ L → γ v ∈ L := by
        intro v hv
        rw [← hγ_mem, Equiv.Perm.mem_support, ne_eq]
        intro hfix
        exact (List.formPerm_apply_mem_ne_self_iff L hnd v hv).2 hlen (γ.injective hfix)
      have hγ_apply_inv : ∀ v : U rt, γ (γ⁻¹ v) = v := fun v => Equiv.apply_symm_apply γ v
      have hγ_inv_mem : ∀ {v}, v ∈ L → γ⁻¹ v ∈ L := by
        intro v hv
        rw [← hγ_mem, Equiv.Perm.mem_support, ne_eq, hγ_apply_inv]
        intro hfix
        have h2 : γ v = v := by
          have := congrArg γ hfix
          rw [hγ_apply_inv] at this
          exact this
        exact (List.formPerm_apply_mem_ne_self_iff L hnd v hv).2 hlen h2
      let g : Equiv.Perm (U rt) → Equiv.Perm (U rt) :=
        fun σ => if ∀ v ∈ L, σ v = v then σ * γ else σ * γ⁻¹
      have h_inner_zero : ∑ σ ∈ Finset.univ.filter (Compat rt E),
          ((Equiv.Perm.sign σ : ℤ) : R) * (-1 : R) ^ σ.support.card = 0 := by
        apply Finset.sum_involution (fun σ _ => g σ)
        · intro σ hσ
          rw [Finset.mem_filter] at hσ
          have hdic := compat_cycle_dichotomy rt hloop L hnd hlen hcycle σ hσ.2
          by_cases hfix : ∀ v ∈ L, σ v = v
          · simp only [g, if_pos hfix]
            have hdisj : Disjoint σ.support γ.support := by
              rw [Finset.disjoint_left]
              intro v hv1 hv2
              rw [Equiv.Perm.mem_support] at hv1
              rw [hγ_mem] at hv2
              exact hv1 (hfix v hv2)
            have hsupp : (σ * γ).support = σ.support ∪ γ.support := by
              ext v
              simp only [Equiv.Perm.mem_support, Equiv.Perm.mul_apply, Finset.mem_union, ne_eq]
              by_cases hv : v ∈ L
              · have hgv : γ v ∈ L := hγ_apply_mem hv
                have hne : γ v ≠ v := (List.formPerm_apply_mem_ne_self_iff L hnd v hv).2 hlen
                simp [hfix _ hgv, hne]
              · have hgv : γ v = v := List.formPerm_apply_of_notMem hv
                simp [hgv]
            have hcard : (σ * γ).support.card = σ.support.card + L.length := by
              rw [hsupp, Finset.card_union_of_disjoint hdisj, hγ_supp, List.toFinset_card_of_nodup hnd]
            have hsign : ((Equiv.Perm.sign (σ * γ) : ℤ) : R) =
                -((Equiv.Perm.sign σ : ℤ) : R) * (-1 : R) ^ L.length := by
              rw [Equiv.Perm.sign_mul, hγ_sign]
              push_cast
              ring
            rw [hcard, hsign, pow_add]
            have hsq : (-1 : R) ^ L.length * (-1 : R) ^ L.length = 1 := by
              rw [← mul_pow]; norm_num
            calc ((Equiv.Perm.sign σ : ℤ) : R) * (-1 : R) ^ σ.support.card +
                  (-((Equiv.Perm.sign σ : ℤ) : R) * (-1 : R) ^ L.length) *
                    ((-1 : R) ^ σ.support.card * (-1 : R) ^ L.length)
                = ((Equiv.Perm.sign σ : ℤ) : R) * (-1 : R) ^ σ.support.card *
                    (1 - ((-1 : R) ^ L.length * (-1 : R) ^ L.length)) := by ring
              _ = 0 := by rw [hsq, sub_self, mul_zero]
          · simp only [g, if_neg hfix]
            have hmv := hdic.resolve_left hfix
            have hdisj : Disjoint (σ * γ⁻¹).support γ.support := by
              rw [Finset.disjoint_left]
              intro v hv1 hv2
              rw [Equiv.Perm.mem_support, Equiv.Perm.mul_apply] at hv1
              rw [hγ_mem] at hv2
              exact hv1 (by rw [hmv _ (hγ_inv_mem hv2)]; exact hγ_apply_inv v)
            have hsupp : σ.support = (σ * γ⁻¹).support ∪ γ.support := by
              ext v
              simp only [Finset.mem_union, Equiv.Perm.mem_support, Equiv.Perm.mul_apply, ne_eq]
              by_cases hv : v ∈ L
              · have hmv' : σ (γ⁻¹ v) = v := by
                  rw [hmv _ (hγ_inv_mem hv)]
                  exact hγ_apply_inv v
                simp only [hmv', not_true_eq_false, false_or]
                rw [hmv v hv]
              · have hgv : γ⁻¹ v = v := by
                  rw [Equiv.Perm.inv_eq_iff_eq, eq_comm]
                  exact List.formPerm_apply_of_notMem hv
                have hgv' : γ v = v := List.formPerm_apply_of_notMem hv
                simp [hgv, hgv']
            have hcard : σ.support.card = (σ * γ⁻¹).support.card + L.length := by
              rw [hsupp, Finset.card_union_of_disjoint hdisj, hγ_supp, List.toFinset_card_of_nodup hnd]
            have hsign : ((Equiv.Perm.sign σ : ℤ) : R) =
                -((Equiv.Perm.sign (σ * γ⁻¹) : ℤ) : R) * (-1 : R) ^ L.length := by
              have hs : σ = (σ * γ⁻¹) * γ := by simp
              conv_lhs => rw [hs, Equiv.Perm.sign_mul, hγ_sign]
              push_cast
              ring
            rw [hcard, hsign, pow_add]
            have hsq : (-1 : R) ^ L.length * (-1 : R) ^ L.length = 1 := by
              rw [← mul_pow]; norm_num
            calc (-((Equiv.Perm.sign (σ * γ⁻¹) : ℤ) : R) * (-1 : R) ^ L.length) *
                  ((-1 : R) ^ (σ * γ⁻¹).support.card * (-1 : R) ^ L.length) +
                  ((Equiv.Perm.sign (σ * γ⁻¹) : ℤ) : R) * (-1 : R) ^ (σ * γ⁻¹).support.card
                = ((Equiv.Perm.sign (σ * γ⁻¹) : ℤ) : R) * (-1 : R) ^ (σ * γ⁻¹).support.card *
                    (1 - ((-1 : R) ^ L.length * (-1 : R) ^ L.length)) := by ring
              _ = 0 := by rw [hsq, sub_self, mul_zero]
        · intro σ _ _
          dsimp only [g]
          split_ifs
          · intro heq
            have h1 : σ * γ = σ * 1 := by simpa using heq
            exact hγ_ne1 (mul_left_cancel h1)
          · intro heq
            have h1 : σ * γ⁻¹ = σ * 1 := by simpa using heq
            exact hγ_ne1 (inv_injective (by simpa using mul_left_cancel h1))
        · intro σ hσ
          rw [Finset.mem_filter] at hσ ⊢
          have hdic := compat_cycle_dichotomy rt hloop L hnd hlen hcycle σ hσ.2
          refine ⟨Finset.mem_univ _, hloop, fun v hv => ?_⟩
          by_cases hfix : ∀ v ∈ L, σ v = v
          · simp only [g, if_pos hfix] at hv ⊢
            by_cases hvL : v ∈ L
            · have hgv : γ v ∈ L := hγ_apply_mem hvL
              simp only [Equiv.Perm.mul_apply, hfix _ hgv]
              obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hvL
              rw [List.formPerm_apply_getElem L hnd i hi]
              exact hcycle i hi
            · have hgv : γ v = v := List.formPerm_apply_of_notMem hvL
              simp only [Equiv.Perm.mul_apply, hgv] at hv ⊢
              exact hσ.2.2 v hv
          · simp only [g, if_neg hfix] at hv ⊢
            have hmv := hdic.resolve_left hfix
            by_cases hvL : v ∈ L
            · exfalso
              apply hv
              simp only [Equiv.Perm.mul_apply, hmv _ (hγ_inv_mem hvL)]
              exact hγ_apply_inv v
            · have hgv : γ⁻¹ v = v := by
                rw [Equiv.Perm.inv_eq_iff_eq, eq_comm]
                exact List.formPerm_apply_of_notMem hvL
              simp only [Equiv.Perm.mul_apply, hgv] at hv ⊢
              exact hσ.2.2 v hv
        · intro σ hσ
          rw [Finset.mem_filter] at hσ
          have hdic := compat_cycle_dichotomy rt hloop L hnd hlen hcycle σ hσ.2
          by_cases hfix : ∀ v ∈ L, σ v = v
          · simp only [g, if_pos hfix]
            have hnotfix : ¬ ∀ v ∈ L, (σ * γ) v = v := by
              intro hall
              have h0 : 0 < L.length := by omega
              have hv0 : L[0] ∈ L := List.getElem_mem h0
              have hgv : γ L[0] ∈ L := hγ_apply_mem hv0
              have := hall L[0] hv0
              rw [Equiv.Perm.mul_apply, hfix _ hgv] at this
              exact (List.formPerm_apply_mem_ne_self_iff L hnd L[0] hv0).2 hlen this
            rw [if_neg hnotfix]
            simp
          · simp only [g, if_neg hfix]
            have hmv := hdic.resolve_left hfix
            have hnowfix : ∀ v ∈ L, (σ * γ⁻¹) v = v := by
              intro v hv
              rw [Equiv.Perm.mul_apply, hmv _ (hγ_inv_mem hv)]
              exact hγ_apply_inv v
            rw [if_pos hnowfix]
            simp
      rw [h_inner_zero, zero_mul]
    · have hfilt : Finset.univ.filter (Compat rt E) = ∅ := by
        ext σ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro hσ
        exact hloop hσ.1
      rw [hfilt, Finset.sum_empty, zero_mul]
  rw [h_tree, h_nontree, add_zero]

end MatrixTree

/-! ## A2. 1D Power Sums & Dual Section -/

section PowerSums

variable (q : ℕ) [Fact q.Prime]

abbrev G (q : ℕ) := {x : ZMod q // x ≠ 0}

theorem card_G : Fintype.card (G q) = q - 1 := by
  have hp : 0 < q := (Fact.out : q.Prime).pos
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  simp [ZMod.card]

theorem sum_pow_G (hq : 3 ≤ q) {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ q - 2) :
    ∑ s : G q, s.1 ^ d = 0 := by
  let P : Polynomial (ZMod q) := Polynomial.X ^ d - 1
  have hP0 : P ≠ 0 := by
    intro h
    have hc := congrArg (fun p : Polynomial (ZMod q) => p.coeff d) h
    simp only [P, Polynomial.coeff_sub, Polynomial.coeff_X_pow, ↓reduceIte, Polynomial.coeff_one,
      show d ≠ 0 by omega, ↓reduceIte, sub_zero] at hc
    exact one_ne_zero hc
  have hdeg : P.natDegree ≤ d := by
    refine (Polynomial.natDegree_sub_le _ _).trans ?_
    simp [Polynomial.natDegree_one]
  have hroots : P.roots.card < Fintype.card (G q) := by
    calc P.roots.card ≤ P.natDegree := Polynomial.card_roots' P
      _ ≤ d := hdeg
      _ < q - 1 := by omega
      _ = Fintype.card (G q) := (card_G q).symm
  have hex : ∃ a : G q, a.1 ∉ P.roots := by
    by_contra h
    push Not at h
    have hinj : Function.Injective (fun a : G q => a.1) := Subtype.val_injective
    have hcard : Fintype.card (G q) ≤ P.roots.toFinset.card := by
      calc Fintype.card (G q) = (Finset.univ.image (fun a : G q => a.1)).card := by
            rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
        _ ≤ P.roots.toFinset.card := Finset.card_le_card (by
            intro x hx
            obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 hx
            exact Multiset.mem_toFinset.2 (h a))
    have hle : P.roots.toFinset.card ≤ P.roots.card := Multiset.toFinset_card_le _
    omega
  obtain ⟨a, ha⟩ := hex
  have ha_ne : a.1 ^ d ≠ 1 := by
    intro heq
    apply ha
    rw [Polynomial.mem_roots hP0, Polynomial.IsRoot.def]
    simp [P, heq]
  let mulA : G q ≃ G q :=
    { toFun := fun s => ⟨a.1 * s.1, mul_ne_zero a.2 s.2⟩
      invFun := fun s => ⟨a.1⁻¹ * s.1, mul_ne_zero (inv_ne_zero a.2) s.2⟩
      left_inv := fun s => Subtype.ext (by dsimp only; rw [← mul_assoc, inv_mul_cancel₀ a.2, one_mul])
      right_inv := fun s => Subtype.ext (by dsimp only; rw [← mul_assoc, mul_inv_cancel₀ a.2, one_mul]) }
  have hsum : ∑ s : G q, s.1 ^ d = ∑ s : G q, (a.1 * s.1) ^ d :=
    (Equiv.sum_comp mulA (fun s : G q => s.1 ^ d)).symm
  have hfac : ∑ s : G q, (a.1 * s.1) ^ d = a.1 ^ d * ∑ s : G q, s.1 ^ d := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => by rw [mul_pow]
  have hzero : (1 - a.1 ^ d) * ∑ s : G q, s.1 ^ d = 0 := by
    calc (1 - a.1 ^ d) * ∑ s : G q, s.1 ^ d
        = ∑ s : G q, s.1 ^ d - a.1 ^ d * ∑ s : G q, s.1 ^ d := by ring
      _ = 0 := by rw [← hfac, ← hsum, sub_self]
  exact (mul_eq_zero.1 hzero).resolve_left (sub_ne_zero.2 ha_ne.symm)

def lambdaQ : (G q → ZMod q) →ₗ[ZMod q] (Fin (q - 2) → ZMod q) where
  toFun x k := ∑ s : G q, s.1 ^ k.1 * x s
  map_add' x y := by
    ext k
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    ext k
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => by ring

theorem lambdaQ_surjective (hq : 3 ≤ q) : LinearMap.range (lambdaQ q) = ⊤ := by
  let M : Matrix (Fin (q - 2)) (G q) (ZMod q) := fun k s => s.1 ^ k.1
  have hlam : lambdaQ q = M.mulVecLin := by
    apply LinearMap.ext
    intro x
    ext k
    rfl
  have hev_inj : Function.Injective M.transpose.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro p hp
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_transpose] at hp
    let P : Polynomial (ZMod q) := ∑ k : Fin (q - 2), Polynomial.C (p k) * Polynomial.X ^ k.1
    have hP0 : P = 0 := by
      by_contra hne
      have hdeg : P.natDegree < q - 2 := by
        refine (Polynomial.natDegree_sum_le_of_forall_le Finset.univ _ ?_).trans_lt (by omega : q - 3 < q - 2)
        intro k _
        refine (Polynomial.natDegree_C_mul_X_pow_le (p k) k.1).trans ?_
        have := k.2
        omega
      have hroots : Fintype.card (G q) ≤ P.roots.card := by
        have hinj : Function.Injective (fun s : G q => s.1) := Subtype.val_injective
        calc Fintype.card (G q) = (Finset.univ.image (fun s : G q => s.1)).card := by
              rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
          _ ≤ P.roots.toFinset.card := Finset.card_le_card (by
              intro x hx
              obtain ⟨s, _, rfl⟩ := Finset.mem_image.1 hx
              rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def]
              have hps := congrFun hp s
              simp only [Matrix.vecMul, dotProduct, Pi.zero_apply, M] at hps
              simpa [P, Polynomial.eval_finsetSum] using hps)
          _ ≤ P.roots.card := Multiset.toFinset_card_le _
      have hcard := Polynomial.card_roots' P
      rw [card_G q] at hroots
      omega
    ext k
    have hc : (∑ x : Fin (q - 2), if k = x then p x else 0) = 0 := by
      have hc0 := congrArg (fun q' : Polynomial (ZMod q) => q'.coeff k.1) hP0
      simpa [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Fin.ext_iff] using hc0
    simpa [Finset.sum_ite_eq] using hc
  have hrank : Module.finrank (ZMod q) (lambdaQ q).range = q - 2 := by
    rw [hlam]
    change M.rank = q - 2
    rw [← Matrix.rank_transpose]
    change Module.finrank (ZMod q) M.transpose.mulVecLin.range = q - 2
    rw [LinearMap.finrank_range_of_inj hev_inj, Module.finrank_fin_fun]
  apply Submodule.eq_top_of_finrank_eq
  rw [hrank, Module.finrank_fin_fun]

theorem ker_lambdaQ (hq : 3 ≤ q) :
    LinearMap.ker (lambdaQ q) = Submodule.span (ZMod q) {fun s : G q => s.1} := by
  let v : G q → ZMod q := fun s => s.1
  have hv_mem : v ∈ LinearMap.ker (lambdaQ q) := by
    rw [LinearMap.mem_ker]
    ext k
    simp only [lambdaQ, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, v]
    have hpow : ∀ s : G q, s.1 ^ k.1 * s.1 = s.1 ^ (k.1 + 1) := fun s => by ring
    simp_rw [hpow]
    exact sum_pow_G q hq (by omega) (by omega)
  have hle : Submodule.span (ZMod q) {v} ≤ LinearMap.ker (lambdaQ q) := by
    rw [Submodule.span_le, Set.singleton_subset_iff]
    exact hv_mem
  have hv0 : v ≠ 0 := by
    intro h
    have h1 := congrFun h ⟨1, one_ne_zero⟩
    simp [v] at h1
  have hdim_span : Module.finrank (ZMod q) (Submodule.span (ZMod q) {v}) = 1 :=
    finrank_span_singleton hv0
  have hdim_ker : Module.finrank (ZMod q) (LinearMap.ker (lambdaQ q)) = 1 := by
    have hrk := LinearMap.finrank_range_add_finrank_ker (lambdaQ q)
    rw [lambdaQ_surjective q hq, finrank_top, Module.finrank_fin_fun, Module.finrank_pi, card_G q] at hrk
    omega
  exact (Submodule.eq_of_le_of_finrank_eq hle (by rw [hdim_span, hdim_ker])).symm

theorem exists_section_lambda (hq : 3 ≤ q) :
    ∃ σ : (Fin (q - 2) → ZMod q) →ₗ[ZMod q] (G q → ZMod q),
      (lambdaQ q) ∘ₗ σ = LinearMap.id :=
  LinearMap.exists_rightInverse_of_surjective (lambdaQ q) (lambdaQ_surjective q hq)

/-! ## A3. `ℓ`-Axis Zero-Sum Induction -/

theorem sum_smul_eq_zero_of_ortho (hq : 3 ≤ q) (ℓ : ℕ) {V : Type*} [AddCommGroup V] [Module (ZMod q) V]
    (w : (Fin ℓ → G q) → V)
    (hw : ∀ (j : Fin ℓ) (a : Fin ℓ → G q), ∑ s : G q, s.1 • w (Function.update a j s) = 0)
    (f : (Fin ℓ → G q) → ZMod q)
    (hf : ∀ k : Fin ℓ → Fin (q - 2),
      ∑ a : Fin ℓ → G q, (∏ j : Fin ℓ, (a j).1 ^ (k j).1) * f a = 0) :
    ∑ a : Fin ℓ → G q, f a • w a = 0 := by
  obtain ⟨σQ, hσQ⟩ := exists_section_lambda q hq
  induction ℓ generalizing V with
  | zero =>
    have hf0 := hf Fin.elim0
    simp only [Finset.univ_unique, Fin.prod_univ_zero, one_mul, Finset.sum_singleton] at hf0
    have huniq : Fin.elim0 = (default : Fin 0 → G q) := Subsingleton.elim _ _
    rw [← huniq] at hf0
    rw [Finset.sum_eq_single Fin.elim0]
    · simp [hf0]
    · intro b _ hb; exact False.elim (hb (Subsingleton.elim _ _))
    · intro h; exact False.elim (h (Finset.mem_univ _))
  | succ ℓ ih =>
    let e : (G q × (Fin ℓ → G q)) ≃ (Fin (ℓ + 1) → G q) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun a => (a 0, Fin.tail a)
        left_inv := fun p => by ext <;> simp
        right_inv := fun a => by simp [Fin.cons_self_tail] }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type_right]
    let x : (Fin ℓ → G q) → (G q → ZMod q) := fun a' s => f (Fin.cons s a')
    have hsplit : ∀ a' s, f (Fin.cons s a') =
        (x a' - σQ (lambdaQ q (x a'))) s + (σQ (lambdaQ q (x a'))) s := by
      intro a' s; simp [x]
    have hker_part : ∑ a' : Fin ℓ → G q, ∑ s : G q,
        (x a' - σQ (lambdaQ q (x a'))) s • w (Fin.cons s a') = 0 := by
      apply Finset.sum_eq_zero
      intro a' _
      have hmem : x a' - σQ (lambdaQ q (x a')) ∈ LinearMap.ker (lambdaQ q) := by
        rw [LinearMap.mem_ker, map_sub]
        have hcomp := LinearMap.congr_fun hσQ (lambdaQ q (x a'))
        simp only [LinearMap.comp_apply, LinearMap.id_apply] at hcomp
        rw [hcomp, sub_self]
      rw [ker_lambdaQ q hq, Submodule.mem_span_singleton] at hmem
      obtain ⟨c, hc⟩ := hmem
      have hrew : ∑ s : G q, (x a' - σQ (lambdaQ q (x a'))) s • w (Fin.cons s a') =
          c • ∑ s : G q, s.1 • w (Function.update (Fin.cons ⟨1, one_ne_zero⟩ a') 0 s) := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        have hcs : (x a' - σQ (lambdaQ q (x a'))) s = c * s.1 := by
          have := congrFun hc s
          simpa [smul_eq_mul] using this.symm
        rw [hcs, mul_smul, Fin.update_cons_zero]
      rw [hrew, hw 0 (Fin.cons ⟨1, one_ne_zero⟩ a'), smul_zero]
    have hsec_part : ∑ a' : Fin ℓ → G q, ∑ s : G q,
        (σQ (lambdaQ q (x a'))) s • w (Fin.cons s a') = 0 := by
      have hexp : ∀ y : Fin (q - 2) → ZMod q,
          y = ∑ k₀ : Fin (q - 2), y k₀ • Pi.single k₀ (1 : ZMod q) := by
        intro y
        ext k
        simp [Finset.sum_apply, Pi.single_apply]
      have hsig : ∀ a' s, (σQ (lambdaQ q (x a'))) s =
          ∑ k₀ : Fin (q - 2), lambdaQ q (x a') k₀ * σQ (Pi.single k₀ 1) s := by
        intro a' s
        conv_lhs => rw [hexp (lambdaQ q (x a'))]
        simp [map_sum, map_smul, Finset.sum_apply, smul_eq_mul]
      simp_rw [hsig, Finset.sum_smul, Finset.sum_comm (s := (Finset.univ : Finset (G q)))]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro k₀ _
      let w_k : (Fin ℓ → G q) → V := fun a' => ∑ s : G q, σQ (Pi.single k₀ 1) s • w (Fin.cons s a')
      let f_k : (Fin ℓ → G q) → ZMod q := fun a' => lambdaQ q (x a') k₀
      have heq_sum : ∑ a' : Fin ℓ → G q, ∑ s : G q,
          (lambdaQ q (x a') k₀ * σQ (Pi.single k₀ 1) s) • w (Fin.cons s a') =
          ∑ a' : Fin ℓ → G q, f_k a' • w_k a' := by
        refine Finset.sum_congr rfl fun a' _ => ?_
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun s _ => by rw [mul_smul]
      rw [heq_sum]
      apply ih w_k
      · intro j a'
        simp only [w_k, Finset.smul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_eq_zero
        intro s _
        have hcomm : ∑ t : G q, t.1 • (σQ (Pi.single k₀ 1) s • w (Fin.cons s (Function.update a' j t))) =
            σQ (Pi.single k₀ 1) s • ∑ t : G q, t.1 • w (Fin.cons s (Function.update a' j t)) := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun t _ => smul_comm t.1 _ _
        rw [hcomm]
        have hupd : ∑ t : G q, t.1 • w (Fin.cons s (Function.update a' j t)) = 0 := by
          have hcons_upd : ∀ t : G q, Fin.cons s (Function.update a' j t) =
              Function.update (Fin.cons s a' : Fin (ℓ + 1) → G q) j.succ t := by
            intro t
            funext i
            cases i using Fin.cases with
            | zero => simp [(Fin.succ_ne_zero j).symm]
            | succ i => simp [Function.update_apply]
          simp_rw [hcons_upd]
          exact hw j.succ (Fin.cons s a')
        rw [hupd, smul_zero]
      · intro k'
        have hf_cons := hf (Fin.cons k₀ k')
        rw [← Equiv.sum_comp e, Fintype.sum_prod_type_right] at hf_cons
        convert hf_cons using 1
        refine Finset.sum_congr rfl fun a' _ => ?_
        simp only [f_k, lambdaQ, LinearMap.coe_mk, AddHom.coe_mk, x, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        simp only [e, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
        ring
    calc ∑ a' : Fin ℓ → G q, ∑ s : G q, f (e (s, a')) • w (e (s, a'))
        = ∑ a' : Fin ℓ → G q, ∑ s : G q,
            ((x a' - σQ (lambdaQ q (x a'))) s • w (Fin.cons s a') +
              (σQ (lambdaQ q (x a'))) s • w (Fin.cons s a')) := by
          refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun s _ => ?_
          simp only [e, Equiv.coe_fn_mk]
          rw [hsplit a' s, add_smul]
      _ = (∑ a' : Fin ℓ → G q, ∑ s : G q, (x a' - σQ (lambdaQ q (x a'))) s • w (Fin.cons s a')) +
            (∑ a' : Fin ℓ → G q, ∑ s : G q, (σQ (lambdaQ q (x a'))) s • w (Fin.cons s a')) := by
          simp only [Finset.sum_add_distrib]
      _ = 0 := by rw [hker_part, hsec_part, add_zero]

end PowerSums

/-! ## A4. Rooted Tree Zero-Sum & Path Tree -/

section RootedTreeZeroSum

variable (q : ℕ) [Fact q.Prime]

def eG (_hq : 3 ≤ q) : Fin (q - 1) ≃ G q where
  toFun i := ⟨((i.1 + 1 : ℕ) : ZMod q), by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hdvd
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega⟩
  invFun s := ⟨s.1.val - 1, by
    have hlt := s.1.val_lt
    have h0 : 0 < s.1.val := by
      by_contra h
      have hz : s.1.val = 0 := by omega
      apply s.2
      rw [← ZMod.natCast_zmod_val s.1, hz, Nat.cast_zero]
    omega⟩
  left_inv i := by
    apply Fin.ext
    have hlt : i.1 + 1 < q := by omega
    change ((i.1 + 1 : ℕ) : ZMod q).val - 1 = i.1
    rw [ZMod.val_natCast_of_lt hlt]
    omega
  right_inv s := by
    apply Subtype.ext
    have h0 : 0 < s.1.val := by
      by_contra h
      have hz : s.1.val = 0 := by omega
      apply s.2
      rw [← ZMod.natCast_zmod_val s.1, hz, Nat.cast_zero]
    have hsub : s.1.val - 1 + 1 = s.1.val := by omega
    simp [hsub]

def treeToA (hq : 3 ≤ q) (E : U (0 : ZMod q) → ZMod q) (hE : IsRootedTree (0 : ZMod q) E) :
    Fin (q - 1) → G q :=
  fun i => ⟨(eG q hq i).1 - E (eG q hq i),
    sub_ne_zero.mpr (isRootedTree_noSelfLoop (0 : ZMod q) hE (eG q hq i)).symm⟩

theorem treeToA_inj (hq : 3 ≤ q) {E₁ E₂ : U (0 : ZMod q) → ZMod q}
    (h₁ : IsRootedTree (0 : ZMod q) E₁) (h₂ : IsRootedTree (0 : ZMod q) E₂)
    (heq : treeToA q hq E₁ h₁ = treeToA q hq E₂ h₂) : E₁ = E₂ := by
  funext v
  have h := congrArg (fun g : G q => g.1) (congrFun heq ((eG q hq).symm v))
  simp only [treeToA, Equiv.apply_symm_apply] at h
  exact sub_right_inj.1 h

theorem rootedTrees_zero_sum (hq : 3 ≤ q) {V : Type*} [AddCommGroup V] [Module (ZMod q) V]
    (w : (Fin (q - 1) → G q) → V)
    (hw : ∀ (j : Fin (q - 1)) (a : Fin (q - 1) → G q),
      ∑ s : G q, s.1 • w (Function.update a j s) = 0) :
    ∑ E : {E : U (0 : ZMod q) → ZMod q // IsRootedTree (0 : ZMod q) E},
      w (treeToA q hq E.1 E.2) = 0 := by
  classical
  let f : (Fin (q - 1) → G q) → ZMod q :=
    fun a => if ∃ (E : U (0 : ZMod q) → ZMod q) (hE : IsRootedTree (0 : ZMod q) E),
      treeToA q hq E hE = a then 1 else 0
  have hsum_w : ∑ E : {E : U (0 : ZMod q) → ZMod q // IsRootedTree (0 : ZMod q) E},
      w (treeToA q hq E.1 E.2) = ∑ a : Fin (q - 1) → G q, f a • w a := by
    symm
    have hsplit : ∑ a : Fin (q - 1) → G q, f a • w a =
        ∑ a ∈ Finset.univ.filter (fun a => ∃ E : U (0 : ZMod q) → ZMod q,
          ∃ hE : IsRootedTree (0 : ZMod q) E, treeToA q hq E hE = a), w a := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a => ∃ E : U (0 : ZMod q) → ZMod q,
        ∃ hE : IsRootedTree (0 : ZMod q) E, treeToA q hq E hE = a)]
      have h1 : ∑ a ∈ Finset.univ.filter (fun a => ∃ E : U (0 : ZMod q) → ZMod q,
          ∃ hE : IsRootedTree (0 : ZMod q) E, treeToA q hq E hE = a), f a • w a =
          ∑ a ∈ Finset.univ.filter (fun a => ∃ E : U (0 : ZMod q) → ZMod q,
            ∃ hE : IsRootedTree (0 : ZMod q) E, treeToA q hq E hE = a), w a := by
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [Finset.mem_filter] at ha
        simp [f, ha.2]
      have h2 : ∑ a ∈ Finset.univ.filter (fun a => ¬ ∃ E : U (0 : ZMod q) → ZMod q,
          ∃ hE : IsRootedTree (0 : ZMod q) E, treeToA q hq E hE = a), f a • w a = 0 := by
        apply Finset.sum_eq_zero
        intro a ha
        rw [Finset.mem_filter] at ha
        simp [f, ha.2]
      rw [h1, h2, add_zero]
    rw [hsplit]
    symm
    refine Finset.sum_bij (fun E _ => treeToA q hq E.1 E.2) ?_ ?_ ?_ ?_
    · intro E _
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, E.1, E.2, rfl⟩
    · intro E₁ _ E₂ _ heq
      exact Subtype.ext (treeToA_inj q hq _ _ heq)
    · intro a ha
      rw [Finset.mem_filter] at ha
      obtain ⟨E, hE, rfl⟩ := ha.2
      exact ⟨⟨E, hE⟩, Finset.mem_univ _, rfl⟩
    · intro E _
      rfl
  rw [hsum_w]
  apply sum_smul_eq_zero_of_ortho q hq (q - 1) w hw f
  intro k
  let d : ZMod q → ℕ := fun v => if hv : v = 0 then 0 else (k ((eG q hq).symm ⟨v, hv⟩)).1
  let c : ZMod q → ZMod q → ZMod q := fun v u => (v - u) ^ d v
  have hmono : ∑ a : Fin (q - 1) → G q, (∏ j : Fin (q - 1), (a j).1 ^ (k j).1) * f a =
      ∑ E ∈ Finset.univ.filter (IsRootedTree (0 : ZMod q)), ∏ v : U (0 : ZMod q), c v.1 (E v) := by
    have hsplit : ∑ a : Fin (q - 1) → G q, (∏ j : Fin (q - 1), (a j).1 ^ (k j).1) * f a =
        ∑ a ∈ Finset.univ.filter (fun a => ∃ E : U (0 : ZMod q) → ZMod q,
          ∃ hE : IsRootedTree (0 : ZMod q) E, treeToA q hq E hE = a),
          ∏ j : Fin (q - 1), (a j).1 ^ (k j).1 := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a => ∃ E : U (0 : ZMod q) → ZMod q,
        ∃ hE : IsRootedTree (0 : ZMod q) E, treeToA q hq E hE = a)]
      have h1 : ∑ a ∈ Finset.univ.filter (fun a => ∃ E : U (0 : ZMod q) → ZMod q,
          ∃ hE : IsRootedTree (0 : ZMod q) E, treeToA q hq E hE = a),
          (∏ j : Fin (q - 1), (a j).1 ^ (k j).1) * f a =
          ∑ a ∈ Finset.univ.filter (fun a => ∃ E : U (0 : ZMod q) → ZMod q,
            ∃ hE : IsRootedTree (0 : ZMod q) E, treeToA q hq E hE = a),
            ∏ j : Fin (q - 1), (a j).1 ^ (k j).1 := by
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [Finset.mem_filter] at ha
        simp [f, ha.2]
      have h2 : ∑ a ∈ Finset.univ.filter (fun a => ¬ ∃ E : U (0 : ZMod q) → ZMod q,
          ∃ hE : IsRootedTree (0 : ZMod q) E, treeToA q hq E hE = a),
          (∏ j : Fin (q - 1), (a j).1 ^ (k j).1) * f a = 0 := by
        apply Finset.sum_eq_zero
        intro a ha
        rw [Finset.mem_filter] at ha
        simp [f, ha.2]
      rw [h1, h2, add_zero]
    rw [hsplit]
    symm
    refine Finset.sum_bij (fun E hE => treeToA q hq E (Finset.mem_filter.1 hE).2) ?_ ?_ ?_ ?_
    · intro E hE
      rw [Finset.mem_filter] at hE ⊢
      exact ⟨Finset.mem_univ _, E, hE.2, rfl⟩
    · intro E₁ h₁ E₂ h₂ heq
      exact treeToA_inj q hq _ _ heq
    · intro a ha
      rw [Finset.mem_filter] at ha
      obtain ⟨E, hE, rfl⟩ := ha.2
      exact ⟨E, Finset.mem_filter.2 ⟨Finset.mem_univ _, hE⟩, rfl⟩
    · intro E hE
      calc ∏ v : U (0 : ZMod q), c v.1 (E v)
          = ∏ i : Fin (q - 1), c (eG q hq i).1 (E (eG q hq i)) :=
            (Equiv.prod_comp (eG q hq) (fun v : U (0 : ZMod q) => c v.1 (E v))).symm
        _ = ∏ i : Fin (q - 1), (treeToA q hq E (Finset.mem_filter.1 hE).2 i).1 ^ (k i).1 := by
            refine Finset.prod_congr rfl fun i _ => ?_
            simp only [c, d, treeToA, (eG q hq i).2, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
  rw [hmono, ← det_laplacian_eq_sum_rootedTrees (0 : ZMod q) c]
  have hL : ∀ v u : U (0 : ZMod q), laplacian (0 : ZMod q) c v u = -((v.1 - u.1) ^ d v.1) := by
    intro v u
    simp only [laplacian]
    split_ifs with hvu
    · subst hvu
      simp only [sub_self]
      have hd_lt : d v.1 ≤ q - 2 := by
        simp only [d, v.2, ↓reduceDIte, Subtype.coe_eta]
        have := (k ((eG q hq).symm v)).2
        omega
      by_cases hd0 : d v.1 = 0
      · simp only [c, hd0, pow_zero, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
        have hp : 1 ≤ q := by omega
        rw [Nat.cast_sub hp, ZMod.natCast_self, zero_sub, Nat.cast_one]
      · have hd1 : 1 ≤ d v.1 := Nat.pos_of_ne_zero hd0
        rw [zero_pow hd0, neg_zero]
        have hsum_er : ∑ z ∈ Finset.univ.erase v.1, (v.1 - z) ^ d v.1 =
            ∑ s : G q, s.1 ^ d v.1 := by
          refine Finset.sum_bij (fun z hz => ⟨v.1 - z, sub_ne_zero.mpr (Ne.symm (Finset.mem_erase.1 hz).1)⟩)
            (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
          · intro z₁ _ z₂ _ heq
            have := congrArg Subtype.val heq
            exact sub_right_inj.1 this
          · intro s _
            refine ⟨v.1 - s.1, Finset.mem_erase.2 ⟨by
              intro heq
              apply s.2
              have : s.1 = 0 := by linear_combination -heq
              exact this, Finset.mem_univ _⟩, Subtype.ext (by ring)⟩
        rw [hsum_er]
        exact sum_pow_G q hq hd1 hd_lt
    · rfl
  let A : Matrix (U (0 : ZMod q)) (Fin (q - 2)) (ZMod q) := fun v r =>
    if r.1 ≤ d v.1 then -(((d v.1).choose r.1 : ZMod q) * v.1 ^ (d v.1 - r.1) * (-1) ^ r.1) else 0
  let B : Matrix (Fin (q - 2)) (U (0 : ZMod q)) (ZMod q) := fun r u => u.1 ^ r.1
  have hAB : laplacian (0 : ZMod q) c = A * B := by
    ext v u
    rw [hL v u, Matrix.mul_apply]
    have hpow : (v.1 - u.1) ^ d v.1 = ∑ r ∈ Finset.range (d v.1 + 1),
        ((d v.1).choose r : ZMod q) * v.1 ^ (d v.1 - r) * (-1) ^ r * u.1 ^ r := by
      rw [sub_eq_neg_add, add_pow]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [neg_pow]
      ring
    rw [hpow, ← Finset.sum_neg_distrib]
    have hd_v : d v.1 = (k ((eG q hq).symm v)).1 := by
      simp only [d, v.2, ↓reduceDIte, Subtype.coe_eta]
    have hsub_rng : Finset.range (d v.1 + 1) ⊆ Finset.range (q - 2) := by
      rw [Finset.range_subset_range, hd_v]
      have hlt := (k ((eG q hq).symm v)).2
      omega
    have hpad : ∑ r ∈ Finset.range (d v.1 + 1),
        -(((d v.1).choose r : ZMod q) * v.1 ^ (d v.1 - r) * (-1) ^ r * u.1 ^ r) =
        ∑ r ∈ Finset.range (q - 2),
          (if r ≤ d v.1 then -(((d v.1).choose r : ZMod q) * v.1 ^ (d v.1 - r) * (-1) ^ r) else 0) * u.1 ^ r := by
      rw [← Finset.sum_subset hsub_rng]
      · refine Finset.sum_congr rfl fun r hr => ?_
        rw [Finset.mem_range] at hr
        have hle : r ≤ d v.1 := by omega
        simp [hle]
      · intro r hr hnot
        rw [Finset.mem_range] at hr hnot
        have hgt : ¬ r ≤ d v.1 := by omega
        simp [hgt]
    rw [hpad, ← Fin.sum_univ_eq_sum_range (fun r => (if r ≤ d v.1 then
        -(((d v.1).choose r : ZMod q) * v.1 ^ (d v.1 - r) * (-1) ^ r) else 0) * u.1 ^ r)]
  rw [hAB]
  have hker_ne : LinearMap.ker B.mulVecLin ≠ ⊥ := by
    intro hbot
    rw [LinearMap.ker_eq_bot] at hbot
    have hle := LinearMap.finrank_le_finrank_of_injective hbot
    rw [Module.finrank_fin_fun, Module.finrank_pi, card_G q] at hle
    omega
  obtain ⟨x, hx_mem, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx_mem
  apply (Matrix.exists_mulVec_eq_zero_iff).1
  refine ⟨x, hx0, ?_⟩
  rw [← Matrix.mulVec_mulVec, hx_mem, Matrix.mulVec_zero]

def pathTree (q : ℕ) : U (0 : ZMod q) → ZMod q := fun v => v.1 - 1

theorem pathTree_isRootedTree (_hq : 3 ≤ q) :
    IsRootedTree (0 : ZMod q) (pathTree q) := by
  intro v
  have hiter : ∀ k : ℕ, (stepFn (0 : ZMod q) (pathTree q))^[k] v.1 =
      if k ≤ v.1.val then ((v.1.val - k : ℕ) : ZMod q) else 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      split_ifs with h1 h2 h2
      · have hk_lt : k < v.1.val := by omega
        have hne : ((v.1.val - k : ℕ) : ZMod q) ≠ 0 := by
          rw [Ne, ZMod.natCast_eq_zero_iff]
          intro hdvd
          have hlt := v.1.val_lt
          have hle := Nat.le_of_dvd (by omega) hdvd
          omega
        simp only [stepFn, hne, ↓reduceDIte, pathTree]
        have hsub : v.1.val - (k + 1) + 1 = v.1.val - k := by omega
        rw [← hsub, Nat.cast_add, Nat.cast_one]
        ring
      · have hkv : k = v.1.val := by omega
        simp [hkv, stepFn]
      · exfalso; omega
      · simp [stepFn]
  rw [hiter (Fintype.card (U (0 : ZMod q))), card_G q]
  have hle : v.1.val ≤ q - 1 := Nat.le_pred_of_lt v.1.val_lt
  by_cases hq1 : q - 1 ≤ v.1.val
  · have heq : v.1.val = q - 1 := by omega
    simp [heq]
  · simp [hle]

theorem treeToA_pathTree (hq : 3 ≤ q) :
    treeToA q hq (pathTree q) (pathTree_isRootedTree q hq) = fun _ => ⟨1, one_ne_zero⟩ := by
  ext i
  simp [treeToA, pathTree]

end RootedTreeZeroSum

end T11A

namespace T11B

/-! ## Algorithm Definition (q-uniform) -/

def stepP (acc : ℕ × List ℕ) (bit : Bool) : ℕ × List ℕ :=
  if bit then (acc.1 + 1, acc.2) else (0, acc.2 ++ [acc.1])

def parseNums (w : List Bool) : List ℕ := (w.foldl stepP (0, [])).2

def mulCap (cap a b : ℕ) : ℕ := min (a * b) cap

def addq (q a b : ℕ) : ℕ := if q == 0 then 0 else (a + b) % q
def mulq (q a b : ℕ) : ℕ := if q == 0 then 0 else (a * b) % q
def negq (q a : ℕ) : ℕ := if q == 0 then 0 else (q - a % q) % q
def invq (qRange : List ℕ) (q a : ℕ) : ℕ :=
  if q == 0 then 0 else qRange.findIdx (fun x => (a * x) % q == 1)

def axpy (q c : ℕ) (x y : List ℕ) : List ℕ :=
  (x.zip y).map (fun p => addq q p.1 (mulq q (negq q c) p.2))

def smul (q c : ℕ) (x : List ℕ) : List ℕ :=
  x.map (mulq q c)

def vadd (q : ℕ) (x y : List ℕ) : List ℕ :=
  (x.zip y).map (fun p => addq q p.1 p.2)

def vzero (nRange : List ℕ) : List ℕ :=
  nRange.map (fun _ => 0)

abbrev Row := ℕ × List ℕ × List ℕ

def redStep (q : ℕ) (xw : List ℕ × List ℕ) (r : Row) : List ℕ × List ℕ :=
  let c := xw.1.getD r.1 0
  (axpy q c xw.1 r.2.1, axpy q c xw.2 r.2.2)

def reduce (q : ℕ) (B : List Row) (xw : List ℕ × List ℕ) : List ℕ × List ℕ :=
  B.foldl (redStep q) xw

def pivotOf (q : ℕ) (x : List ℕ) : ℕ :=
  x.findIdx (fun a => if q == 0 then false else a % q != 0)

abbrev DepState := List Row × Bool × List ℕ

def okDep (q e d : ℕ) (st : DepState) : Bool :=
  (st.1.length ≤ d) &&
  st.1.all (fun row =>
    row.1 ≤ d && row.2.1.length ≤ d && row.2.2.length ≤ e &&
    row.2.1.all (· ≤ q) && row.2.2.all (· ≤ q)) &&
  (st.2.2.length ≤ e) && st.2.2.all (· ≤ q)

def depStep (eRange qRange : List ℕ) (q d : ℕ) (W_list : List (List ℕ))
    (st : DepState) (k : ℕ) : DepState :=
  let next :=
    if st.2.1 then st
    else
      let e_k := eRange.map (fun j => if j == k then 1 else 0)
      let W_k := W_list.getD k []
      let r := reduce q st.1 (W_k, e_k)
      let p := pivotOf q r.1
      if p < r.1.length then
        let c := invq qRange q (r.1.getD p 0)
        (st.1 ++ [(p, smul q c r.1, smul q c r.2)], false, [])
      else
        ([], true, r.2)
  if okDep q W_list.length d next then next else ([], false, [])

def findDep (allRange qRange : List ℕ) (q : ℕ) (W_list : List (List ℕ)) : List ℕ :=
  let eRange := allRange.take W_list.length
  let d := (W_list.getD 0 []).length
  (eRange.foldl (depStep eRange qRange q d W_list) ([], false, [])).2.2

abbrev Block := List (List ℕ × List ℕ)

def okBlocks (L q n m : ℕ) (blocks : List Block) : Bool :=
  (q ≤ L) && (n ≤ L) && (m ≤ L) &&
  (blocks.length ≤ m) &&
  ((blocks.map List.length).sum ≤ q * m) &&
  ((blocks.flatMap (fun b => b.map (fun e => e.2.length))).sum ≤ m) &&
  blocks.all (fun b => b.all (fun e =>
    e.1.length ≤ n && e.1.all (· ≤ q) && e.2.all (· ≤ m)))

def buildChunk (allRange qRange nRange : List ℕ) (q _n : ℕ)
    (blocks : List Block) (Aprev E : ℕ) (c : ℕ) : Block :=
  let chunk := (blocks.drop (c * E)).take E
  let W_list := chunk.map (fun b => b.flatMap Prod.fst)
  let dep := findDep allRange qRange q W_list
  let prevIdx := allRange.take Aprev
  let eRange := allRange.take E
  (qRange.drop 1).flatMap (fun s =>
    let ks := eRange.filter (fun k => dep.getD k 0 == s)
    prevIdx.map (fun idx' =>
      let w' := ks.foldl (fun acc k => vadd q acc ((chunk.getD k []).getD idx' ([], [])).1) (vzero nRange)
      let supp' := ks.flatMap (fun k => ((chunk.getD k []).getD idx' ([], [])).2)
      (w', supp')))

def levelStep (allRange qRange nRange : List ℕ) (q n m : ℕ)
    (blocks : List Block) (_ℓ : ℕ) : List Block :=
  let Aprev := (blocks.getD 0 []).length
  let E := Aprev * (n + 1)
  let numChunks := if E == 0 then 0 else blocks.length / E
  let rawNext := (allRange.take numChunks).map (buildChunk allRange qRange nRange q n blocks Aprev E)
  if okBlocks allRange.length q n m rawNext then rawNext else []

def levelLoop (allRange qRange nRange : List ℕ) (q n m : ℕ)
    (blocks0 : List Block) : List Block :=
  (qRange.drop 1).foldl (levelStep allRange qRange nRange q n m) blocks0

def qPowersList (qRange : List ℕ) (q qPow : ℕ) : List ℕ :=
  ((qRange.drop 1).foldl (fun acc _ => (min (acc.1 * q) (qPow + 1), acc.2 ++ [acc.1])) (1, [])).2

def evalTreeAt (q : ℕ) (qPowers : List ℕ) (t : ℕ) : List ℕ :=
  qPowers.map (fun p => if p == 0 || q == 0 then 0 else (t / p) % q)

def isRootedTreeBool (qRange : List ℕ) (E_vals : List ℕ) : Bool :=
  (qRange.drop 1).all (fun v =>
    (qRange.drop 1).foldl (fun x _ => if x == 0 then 0 else E_vals.getD (x - 1) 0) v == 0)

def treeIdx (qRange : List ℕ) (q bound : ℕ) (E_vals : List ℕ) : ℕ :=
  (qRange.drop 1).foldl (fun acc v =>
    let ev := E_vals.getD (v - 1) 0
    let av := if q == 0 then 0 else (v + (q - ev % q)) % q
    min (acc * (q - 1) + (av - 1)) bound) 0

def readout (allRange qRange : List ℕ) (q qPow : ℕ) (finalBlock : Block) : List ℕ :=
  let qPowers := qPowersList qRange q qPow
  (allRange.take qPow).flatMap (fun t =>
    let E_vals := evalTreeAt q qPowers t
    if isRootedTreeBool qRange E_vals then
      (finalBlock.getD (treeIdx qRange q finalBlock.length E_vals) ([], [])).2
    else [])

def computeSelected (raw : List Bool) : List ℕ :=
  let L := raw.length
  let allRange := List.range L
  let nums := parseNums raw
  let q := nums.getD 0 0
  let n := nums.getD 1 0
  let m := nums.getD 2 0
  let ent := nums.drop 3
  let qRange := allRange.take q
  let nRange := allRange.take n
  let mRange := allRange.take m
  let m_q1 := ((qRange.drop 1).foldl (fun acc _ =>
    (mulCap (m + 1) acc.1 (mulCap (m + 1) acc.2 (n + 1)), mulCap (m + 1) acc.2 (q - 1))) (1, 1)).1
  let qPow := (qRange.drop 1).foldl (fun acc _ => mulCap (m + 1) acc q) 1
  let H := mRange.map (fun i => (ent.drop (i * n)).take n)
  let valid := (3 ≤ q) && (1 ≤ n) && (m_q1 ≤ m) && (qPow ≤ m) &&
               (q < L) && (m < L) && (n < L) &&
               (H.length == m) && H.all (fun r => r.length == n && r.all (fun x => x < q))
  if !valid then []
  else
    let blocks0 : List Block := (allRange.take m_q1).map (fun i => [(H.getD i [], [i])])
    let finalBlocks := levelLoop allRange qRange nRange q n m blocks0
    let finalBlock := finalBlocks.getD 0 []
    readout allRange qRange q qPow finalBlock

def evalUniv (raw : List Bool) : List Bool :=
  let L := raw.length
  let allRange := List.range L
  let nums := parseNums raw
  let q := nums.getD 0 0
  let n := nums.getD 1 0
  let m := nums.getD 2 0
  let ent := nums.drop 3
  let qRange := allRange.take q
  let nRange := allRange.take n
  let mRange := allRange.take m
  let m_q1 := ((qRange.drop 1).foldl (fun acc _ =>
    (mulCap (m + 1) acc.1 (mulCap (m + 1) acc.2 (n + 1)), mulCap (m + 1) acc.2 (q - 1))) (1, 1)).1
  let qPow := (qRange.drop 1).foldl (fun acc _ => mulCap (m + 1) acc q) 1
  let H := mRange.map (fun i => (ent.drop (i * n)).take n)
  let valid := (3 ≤ q) && (1 ≤ n) && (m_q1 ≤ m) && (qPow ≤ m) &&
               (q < L) && (m < L) && (n < L) &&
               (H.length == m) && H.all (fun r => r.length == n && r.all (fun x => x < q))
  if !valid then
    if (n == 0) && (1 ≤ m) && (m < L) then
      true :: (mRange.drop 1).map (fun _ => false)
    else
      mRange.map (fun _ => false)
  else
    let blocks0 : List Block := (allRange.take m_q1).map (fun i => [(H.getD i [], [i])])
    let finalBlocks := levelLoop allRange qRange nRange q n m blocks0
    let finalBlock := finalBlocks.getD 0 []
    let selected := readout allRange qRange q qPow finalBlock
    mRange.map (fun i => selected.any (fun x => x == i))

/-! ## Parsing Exactness on Encoded Instances -/

section Parsing

open F3SubsetSum F3SubsetSum.Supplement

theorem foldl_stepP_unaryD (a : ℕ) (w : List Bool) (done : List ℕ) :
    (unaryD a ++ w).foldl stepP (0, done) = w.foldl stepP (0, done ++ [a]) := by
  have h : ∀ k c, (List.replicate k true).foldl stepP (c, done) = (c + k, done) := by
    intro k
    induction k with
    | zero => intro c; rfl
    | succ k ih =>
      intro c
      rw [List.replicate_succ, List.foldl_cons]
      simp only [stepP, if_true]
      rw [ih]; congr 1; omega
  simp only [unaryD, unary, List.append_assoc, List.foldl_append, h, List.foldl_cons, List.foldl_nil, stepP]
  simp

theorem foldl_stepP_flat (L : List ℕ) (w : List Bool) (done : List ℕ) :
    (L.flatMap unaryD ++ w).foldl stepP (0, done) = w.foldl stepP (0, done ++ L) := by
  induction L generalizing done with
  | nil => simp
  | cons a L ih =>
    rw [List.flatMap_cons, List.append_assoc, foldl_stepP_unaryD, ih]
    simp

def instNums {q n m : ℕ} (h : Fin m → Fin n → ZMod q) : List ℕ :=
  q :: n :: m :: (List.finRange m).flatMap (fun i => (List.finRange n).map (fun j => (h i j).val))

theorem parseNums_inst {q n m : ℕ} (h : Fin m → Fin n → ZMod q) :
    parseNums (unaryD q ++ encodeSubsetSumInstance h) = instNums h := by
  unfold parseNums encodeSubsetSumInstance instNums
  have e1 : (List.finRange m).flatMap (fun i => (List.finRange n).flatMap (fun j => unaryD (h i j).val)) =
      ((List.finRange m).flatMap (fun i => (List.finRange n).map (fun j => (h i j).val))).flatMap unaryD := by
    rw [List.flatMap_assoc]; congr 1; funext i; rw [List.flatMap_map]
  have e2 : unaryD q ++ (unaryD n ++ unaryD m ++
      (List.finRange m).flatMap (fun i => (List.finRange n).flatMap (fun j => unaryD (h i j).val))) =
      (instNums h).flatMap unaryD := by
    simp only [instNums, e1, List.flatMap_cons, List.append_assoc]
  rw [e2]
  have hfl := foldl_stepP_flat (instNums h) [] []
  simp only [List.append_nil, List.nil_append] at hfl
  rw [hfl]
  rfl

theorem drop_take_flatten {α : Type} (L : List (List α)) (k : ℕ) (hL : ∀ l ∈ L, l.length = k)
    (rest : List α) (i : ℕ) (hi : i < L.length) :
    ((L.flatten ++ rest).drop (i * k)).take k = L[i] := by
  induction L generalizing i with
  | nil => simp at hi
  | cons l L ih =>
    have hl := hL l List.mem_cons_self
    rcases i with _ | i
    · simp only [List.getElem_cons_zero, zero_mul, List.drop_zero, List.flatten_cons, List.append_assoc]
      rw [List.take_append_of_le_length (by rw [hl]), ← hl, List.take_length]
    · rw [List.flatten_cons, List.append_assoc, show (i + 1) * k = k + i * k by ring, ← List.drop_drop,
        List.drop_left' hl]
      exact ih (fun l' hl' => hL l' (List.mem_cons_of_mem _ hl')) i (by simpa using hi)

theorem length_unaryD (v : ℕ) : (unaryD v).length = v + 1 := by simp [unaryD, unary]

theorem length_inst_ge {q n m : ℕ} (h : Fin m → Fin n → ZMod q) :
    q + n + m + 3 ≤ (unaryD q ++ encodeSubsetSumInstance h).length := by
  simp only [encodeSubsetSumInstance, List.length_append, length_unaryD]
  omega

theorem H_parse_eq {q n m : ℕ} (h : Fin m → Fin n → ZMod q) :
    let raw := unaryD q ++ encodeSubsetSumInstance h
    let ent := (parseNums raw).drop 3
    let mRange := (List.range raw.length).take m
    mRange.map (fun i => (ent.drop (i * n)).take n) =
      (List.finRange m).map (fun i => (List.finRange n).map (fun j => (h i j).val)) := by
  intro raw ent mRange
  have hlen := length_inst_ge h
  have hm_le : m ≤ raw.length := by dsimp [raw]; omega
  have hmRange : mRange = List.range m := by
    simp only [mRange, List.take_range, min_eq_left hm_le]
  have hent : ent = (List.finRange m).flatMap (fun i => (List.finRange n).map (fun j => (h i j).val)) := by
    simp only [ent, raw, parseNums_inst, instNums, List.drop_succ_cons, List.drop_zero]
  rw [hmRange, hent, ← List.map_coe_finRange_eq_range, List.map_map]
  refine List.map_congr_left fun i _ => ?_
  let L := (List.finRange m).map (fun r => (List.finRange n).map (fun j => (h r j).val))
  have hL : ∀ l ∈ L, l.length = n := by
    intro l hl
    obtain ⟨r, _, rfl⟩ := List.mem_map.1 hl
    simp
  have hfl : (List.finRange m).flatMap (fun r => (List.finRange n).map (fun j => (h r j).val)) =
      L.flatten ++ [] := by
    rw [List.append_nil]
    rfl
  rw [hfl]
  have hi : i.1 < L.length := by simp [L]
  have hdt := drop_take_flatten L n hL [] i.1 hi
  simpa [L] using hdt

end Parsing

/-! ## Parameter Bounds & Validity on Encoded Instances -/

section ParamBounds

open F3SubsetSum F3SubsetSum.Supplement

def A_fn (q ℓ : ℕ) : ℕ := (q - 1) ^ ℓ

def remExp (q ℓ : ℕ) : ℕ := ∑ j ∈ Finset.Ico ℓ (q - 1), j

def B_fn (q n ℓ : ℕ) : ℕ := (q - 1) ^ remExp q ℓ * (n + 1) ^ (q - 1 - ℓ)

theorem A_fn_pos {q : ℕ} (hq : 3 ≤ q) (ℓ : ℕ) : 0 < A_fn q ℓ :=
  Nat.pow_pos (by omega)

theorem remExp_succ {q ℓ : ℕ} (hℓ : ℓ < q - 1) :
    remExp q ℓ = ℓ + remExp q (ℓ + 1) := by
  simpa [remExp] using Finset.sum_eq_sum_Ico_succ_bot hℓ id

theorem remExp_mono {q ℓ₁ ℓ₂ : ℕ} (hℓ : ℓ₁ ≤ ℓ₂) :
    remExp q ℓ₂ ≤ remExp q ℓ₁ :=
  Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_left hℓ)

theorem remExp_zero_eq_range (q : ℕ) :
    remExp q 0 = ∑ j ∈ Finset.range (q - 1), j := by
  simp [remExp, Nat.Ico_zero_eq_range]

theorem remExp_zero_le (q : ℕ) : remExp q 0 ≤ q ^ 2 := by
  rw [remExp_zero_eq_range]
  have h1 : ∑ j ∈ Finset.range (q - 1), j ≤ (Finset.range (q - 1)).card • q :=
    Finset.sum_le_card_nsmul _ _ q (fun j hj => by rw [Finset.mem_range] at hj; omega)
  rw [Finset.card_range, smul_eq_mul] at h1
  calc ∑ j ∈ Finset.range (q - 1), j ≤ (q - 1) * q := h1
    _ ≤ q * q := Nat.mul_le_mul_right q (Nat.sub_le q 1)
    _ = q ^ 2 := by ring

theorem B_fn_pos {q : ℕ} (hq : 3 ≤ q) (n ℓ : ℕ) : 0 < B_fn q n ℓ := by
  unfold B_fn
  exact Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))

theorem B_fn_antitone {q : ℕ} (hq : 3 ≤ q) (n : ℕ) {ℓ₁ ℓ₂ : ℕ} (hℓ : ℓ₁ ≤ ℓ₂) :
    B_fn q n ℓ₂ ≤ B_fn q n ℓ₁ := by
  unfold B_fn
  exact Nat.mul_le_mul
    (Nat.pow_le_pow_right (by omega) (remExp_mono hℓ))
    (Nat.pow_le_pow_right (by omega) (by omega))

theorem B_fn_step {q : ℕ} (n ℓ : ℕ) (hℓ : ℓ < q - 1) :
    B_fn q n ℓ = B_fn q n (ℓ + 1) * (A_fn q ℓ * (n + 1)) := by
  unfold B_fn A_fn
  rw [remExp_succ hℓ, pow_add]
  have hsub : q - 1 - ℓ = (q - 1 - (ℓ + 1)) + 1 := by omega
  rw [hsub, pow_succ]
  ring

theorem B_fn_last (q n : ℕ) : B_fn q n (q - 1) = 1 := by
  simp [B_fn, remExp]

theorem B_fn_zero_le {q n m : ℕ} (hq : 3 ≤ q) (hm : q ^ (q ^ 2) * (n + 1) ^ (q - 1) ≤ m) :
    B_fn q n 0 ≤ m := by
  unfold B_fn
  rw [Nat.sub_zero]
  have h1 : (q - 1) ^ remExp q 0 ≤ q ^ remExp q 0 :=
    Nat.pow_le_pow_left (Nat.sub_le q 1) _
  have h2 : q ^ remExp q 0 ≤ q ^ (q ^ 2) :=
    Nat.pow_le_pow_right (by omega) (remExp_zero_le q)
  have h3 : (q - 1) ^ remExp q 0 * (n + 1) ^ (q - 1) ≤ q ^ (q ^ 2) * (n + 1) ^ (q - 1) :=
    Nat.mul_le_mul_right _ (h1.trans h2)
  exact h3.trans hm

theorem q_pow_le {q n m : ℕ} (hq : 3 ≤ q) (hm : q ^ (q ^ 2) * (n + 1) ^ (q - 1) ≤ m) :
    q ^ (q - 1) ≤ m := by
  have hsq : q ≤ q ^ 2 := by nlinarith
  have h1 : q - 1 ≤ q ^ 2 := by omega
  have h2 : q ^ (q - 1) ≤ q ^ (q ^ 2) := Nat.pow_le_pow_right (by omega) h1
  have h3 : 1 ≤ (n + 1) ^ (q - 1) := Nat.one_le_pow _ _ (by omega)
  calc q ^ (q - 1) = q ^ (q - 1) * 1 := by ring
    _ ≤ q ^ (q ^ 2) * (n + 1) ^ (q - 1) := Nat.mul_le_mul h2 h3
    _ ≤ m := hm

theorem foldl_ignore {α β : Type*} (f : β → β) (l : List α) (b : β) :
    l.foldl (fun acc _ => f acc) b = f^[l.length] b := by
  induction l generalizing b with
  | nil => rfl
  | cons a l ih => simp [List.length_cons, Function.iterate_succ_apply, ih]

theorem m_q1_fold_exact {q n m : ℕ} (hq : 3 ≤ q) (hm : q ^ (q ^ 2) * (n + 1) ^ (q - 1) ≤ m) :
    ∀ k ≤ q - 1,
      (fun acc => (mulCap (m + 1) acc.1 (mulCap (m + 1) acc.2 (n + 1)), mulCap (m + 1) acc.2 (q - 1)))^[k] (1, 1) =
      (∏ j ∈ Finset.range k, ((q - 1) ^ j * (n + 1)), (q - 1) ^ k) := by
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    have hB0 : B_fn q n 0 ≤ m := B_fn_zero_le hq hm
    have hsum_le : ∑ j ∈ Finset.range (k + 1), j ≤ remExp q 0 := by
      rw [remExp_zero_eq_range]
      exact Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr hk)
    have hprod_eq : ∀ t : ℕ, ∏ j ∈ Finset.range t, ((q - 1) ^ j * (n + 1)) =
        (q - 1) ^ (∑ j ∈ Finset.range t, j) * (n + 1) ^ t := by
      intro t
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_const, Finset.card_range]
    have hprod_le : (∏ j ∈ Finset.range k, ((q - 1) ^ j * (n + 1))) * ((q - 1) ^ k * (n + 1)) ≤ m := by
      rw [← Finset.prod_range_succ, hprod_eq (k + 1)]
      calc (q - 1) ^ (∑ j ∈ Finset.range (k + 1), j) * (n + 1) ^ (k + 1)
          ≤ (q - 1) ^ remExp q 0 * (n + 1) ^ (q - 1) :=
            Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) hsum_le)
              (Nat.pow_le_pow_right (by omega) hk)
        _ = B_fn q n 0 := by simp [B_fn]
        _ ≤ m := hB0
    have hpow_le : (q - 1) ^ (k + 1) ≤ m := by
      calc (q - 1) ^ (k + 1) ≤ q ^ (q - 1) := by
            calc (q - 1) ^ (k + 1) ≤ (q - 1) ^ (q - 1) := Nat.pow_le_pow_right (by omega) hk
              _ ≤ q ^ (q - 1) := Nat.pow_le_pow_left (Nat.sub_le q 1) _
        _ ≤ m := q_pow_le hq hm
    have hfac_le : (q - 1) ^ k * (n + 1) ≤ m := by
      have hpos : 1 ≤ ∏ j ∈ Finset.range k, ((q - 1) ^ j * (n + 1)) := by
        rw [hprod_eq]
        exact Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
      calc (q - 1) ^ k * (n + 1) = 1 * ((q - 1) ^ k * (n + 1)) := by ring
        _ ≤ (∏ j ∈ Finset.range k, ((q - 1) ^ j * (n + 1))) * ((q - 1) ^ k * (n + 1)) :=
            Nat.mul_le_mul_right _ hpos
        _ ≤ m := hprod_le
    simp only [mulCap]
    rw [min_eq_left (Nat.le_trans hfac_le (Nat.le_succ m)),
        min_eq_left (Nat.le_trans hprod_le (Nat.le_succ m)),
        ← pow_succ, min_eq_left (Nat.le_trans hpow_le (Nat.le_succ m)),
        ← Finset.prod_range_succ]

theorem m_q1_eq {q n m L : ℕ} (hq : 3 ≤ q) (hqL : q ≤ L)
    (hm : q ^ (q ^ 2) * (n + 1) ^ (q - 1) ≤ m) :
    (((List.range L).take q).drop 1).foldl (fun acc _ =>
      (mulCap (m + 1) acc.1 (mulCap (m + 1) acc.2 (n + 1)), mulCap (m + 1) acc.2 (q - 1))) (1, 1) =
    (B_fn q n 0, (q - 1) ^ (q - 1)) := by
  have hlen : (((List.range L).take q).drop 1).length = q - 1 := by
    simp [List.take_range, min_eq_left hqL]
  rw [foldl_ignore, hlen, m_q1_fold_exact hq hm (q - 1) le_rfl]
  ext
  · dsimp only [B_fn]
    rw [remExp_zero_eq_range, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
      Finset.prod_const, Finset.card_range, Nat.sub_zero]
  · rfl

theorem qPow_fold_exact {q n m : ℕ} (hq : 3 ≤ q) (hm : q ^ (q ^ 2) * (n + 1) ^ (q - 1) ≤ m) :
    ∀ k ≤ q - 1,
      (fun acc => mulCap (m + 1) acc q)^[k] 1 = q ^ k := by
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih (by omega), mulCap, ← pow_succ]
    have hle : q ^ (k + 1) ≤ m :=
      (Nat.pow_le_pow_right (by omega) hk).trans (q_pow_le hq hm)
    exact min_eq_left (Nat.le_trans hle (Nat.le_succ m))

theorem qPow_eq {q n m L : ℕ} (hq : 3 ≤ q) (hqL : q ≤ L)
    (hm : q ^ (q ^ 2) * (n + 1) ^ (q - 1) ≤ m) :
    (((List.range L).take q).drop 1).foldl (fun acc _ => mulCap (m + 1) acc q) 1 = q ^ (q - 1) := by
  have hlen : (((List.range L).take q).drop 1).length = q - 1 := by
    simp [List.take_range, min_eq_left hqL]
  rw [foldl_ignore, hlen]
  exact qPow_fold_exact hq hm (q - 1) le_rfl

theorem evalUniv_valid_true {q n m : ℕ} [Fact q.Prime] (hq : 3 ≤ q) (hn : 1 ≤ n)
    (hm : q ^ (q ^ 2) * (n + 1) ^ (q - 1) ≤ m) (h : Fin m → Fin n → ZMod q) :
    let raw := unaryD q ++ F3SubsetSum.Supplement.encodeSubsetSumInstance h
    let L := raw.length
    let allRange := List.range L
    let nums := parseNums raw
    let q' := nums.getD 0 0
    let n' := nums.getD 1 0
    let m' := nums.getD 2 0
    let ent := nums.drop 3
    let qRange := allRange.take q'
    let mRange := allRange.take m'
    let m_q1 := ((qRange.drop 1).foldl (fun acc _ =>
      (mulCap (m' + 1) acc.1 (mulCap (m' + 1) acc.2 (n' + 1)), mulCap (m' + 1) acc.2 (q' - 1))) (1, 1)).1
    let qPow := (qRange.drop 1).foldl (fun acc _ => mulCap (m' + 1) acc q') 1
    let H := mRange.map (fun i => (ent.drop (i * n')).take n')
    (q' = q ∧ n' = n ∧ m' = m ∧ m_q1 = B_fn q n 0 ∧ qPow = q ^ (q - 1)) ∧
    ((3 ≤ q') && (1 ≤ n') && (m_q1 ≤ m') && (qPow ≤ m') &&
     (q' < L) && (m' < L) && (n' < L) &&
     (H.length == m') && H.all (fun r => r.length == n' && r.all (fun x => x < q'))) = true := by
  intro raw L allRange nums q' n' m' ent qRange mRange m_q1 qPow H
  have hnums : nums = q :: n :: m :: (List.finRange m).flatMap (fun i => (List.finRange n).map (fun j => (h i j).val)) := by
    simp [nums, raw, parseNums_inst, instNums]
  have hq' : q' = q := by simp [q', hnums]
  have hn' : n' = n := by simp [n', hnums]
  have hm' : m' = m := by simp [m', hnums]
  have hlen := length_inst_ge h
  have hqL : q < L := by dsimp [L, raw]; omega
  have hmL : m < L := by dsimp [L, raw]; omega
  have hnL : n < L := by dsimp [L, raw]; omega
  have hm_q1 : m_q1 = B_fn q n 0 := by
    dsimp [m_q1, qRange, allRange]
    rw [hq', hn', hm']
    exact congrArg Prod.fst (m_q1_eq hq hqL.le hm)
  have hqPow : qPow = q ^ (q - 1) := by
    dsimp [qPow, qRange, allRange]
    rw [hq', hm']
    exact qPow_eq hq hqL.le hm
  refine ⟨⟨hq', hn', hm', hm_q1, hqPow⟩, ?_⟩
  have hm_q1_le : B_fn q n 0 ≤ m := B_fn_zero_le hq hm
  have hqPow_le : q ^ (q - 1) ≤ m := q_pow_le hq hm
  have hH : H = (List.finRange m).map (fun i => (List.finRange n).map (fun j => (h i j).val)) := by
    dsimp [H, mRange, allRange, ent]
    rw [hn', hm']
    exact H_parse_eq h
  have hHlen : H.length = m := by rw [hH]; simp
  have hHall : H.all (fun r => r.length == n && r.all (fun x => x < q)) = true := by
    rw [hH, List.all_map]
    simp only [List.all_eq_true, Function.comp_apply, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    intro i _
    refine ⟨by simp, fun x hx => ?_⟩
    obtain ⟨j, _, rfl⟩ := List.mem_map.1 hx
    exact ZMod.val_lt _
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨by omega, by omega⟩, by rw [hm_q1, hm']; exact hm_q1_le⟩,
    by rw [hqPow, hm']; exact hqPow_le⟩, by omega⟩, by omega⟩, by omega⟩, by rw [hHlen, hm']⟩, ?_⟩
  simpa [hn', hq'] using hHall

theorem evalUniv_n_zero {q m : ℕ} [Fact q.Prime] (hq : 3 ≤ q)
    (hm : q ^ (q ^ 2) * (0 + 1) ^ (q - 1) ≤ m) (h : Fin m → Fin 0 → ZMod q) :
    evalUniv (unaryD q ++ F3SubsetSum.Supplement.encodeSubsetSumInstance h) =
      F3SubsetSum.Supplement.encodeSubset ({⟨0, by
        have hpos : 0 < q ^ (q ^ 2) * (0 + 1) ^ (q - 1) :=
          Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
        omega⟩} : Finset (Fin m)) := by
  have hm_pos : 1 ≤ m := by
    have hpos : 0 < q ^ (q ^ 2) * (0 + 1) ^ (q - 1) :=
      Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
    omega
  have hlen := length_inst_ge h
  set raw := unaryD q ++ F3SubsetSum.Supplement.encodeSubsetSumInstance h
  have hnums : parseNums raw = q :: 0 :: m :: [] := by
    simp [raw, parseNums_inst, instNums]
  have hmL : m < raw.length := by dsimp [raw] at hlen ⊢; omega
  have hmR : ((List.range raw.length).take m) = List.range m := by
    rw [List.take_range, min_eq_left hmL.le]
  have hdrop : ((List.range m).drop 1).map (fun _ => false) = List.replicate (m - 1) false := by
    have hlen_d : ((List.range m).drop 1).length = m - 1 := by simp
    rw [List.map_const', hlen_d]
  have heval : evalUniv raw = true :: List.replicate (m - 1) false := by
    unfold evalUniv
    dsimp only
    simp only [hnums, List.getD_cons_zero, List.getD_cons_succ]
    simp only [Bool.not_and, show ¬(1 ≤ 0) by omega, decide_false,
      Bool.not_false, Bool.true_or, Bool.or_true, ↓reduceIte, beq_self_eq_true, Bool.true_and,
      hm_pos, hmL, decide_true, hmR, hdrop]
  rw [heval]
  unfold F3SubsetSum.Supplement.encodeSubset
  cases m with
  | zero => omega
  | succ m' =>
    rw [List.finRange_succ, List.map_cons]
    simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, Finset.mem_singleton, Fin.ext_iff,
      Fin.val_zero, decide_true, List.cons.injEq, true_and]
    have htail : List.map (fun i : Fin (m' + 1) => decide (i.1 = 0))
        ((List.finRange m').map Fin.succ) = List.replicate m' false := by
      rw [List.map_map]
      have hfn : ((fun i : Fin (m' + 1) => decide (i.1 = 0)) ∘ Fin.succ) = fun _ => false := by
        funext i; simp
      rw [hfn, List.map_const', List.length_finRange]
    exact htail.symm

end ParamBounds

/-! ## Echelon Algebra & `findDep` Specification -/

section Echelon

def toV (q : ℕ) (x : List ℕ) : ℕ → ZMod q := fun i => ((x.getD i 0 : ℕ) : ZMod q)

theorem toV_zip_map {q : ℕ} (x y : List ℕ) (hl : x.length = y.length) (f : ℕ → ℕ → ℕ)
    (g : ZMod q → ZMod q → ZMod q) (hf : ∀ a b, ((f a b : ℕ) : ZMod q) = g a b) (hg : g 0 0 = 0) :
    toV q ((x.zip y).map (fun p => f p.1 p.2)) = fun i => g (toV q x i) (toV q y i) := by
  funext i
  unfold toV
  by_cases hi : i < x.length
  · have hi' : i < y.length := hl ▸ hi
    rw [List.getD_eq_getElem _ _ (by simp [hi, hi']), List.getD_eq_getElem _ _ hi,
      List.getD_eq_getElem _ _ hi']
    simp [hf]
  · have hi' : ¬ i < y.length := hl ▸ hi
    rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega),
      List.getD_eq_default _ _ (by omega)]
    simp [hg]

theorem cast_addq {q : ℕ} (hq : q ≠ 0) (a b : ℕ) : ((addq q a b : ℕ) : ZMod q) = a + b := by
  simp [addq, hq, ZMod.natCast_mod]

theorem cast_mulq {q : ℕ} (hq : q ≠ 0) (a b : ℕ) : ((mulq q a b : ℕ) : ZMod q) = a * b := by
  simp [mulq, hq, ZMod.natCast_mod]

theorem cast_negq {q : ℕ} (hq : q ≠ 0) (a : ℕ) : ((negq q a : ℕ) : ZMod q) = -a := by
  have _ : NeZero q := ⟨hq⟩
  unfold negq
  simp only [hq, beq_iff_eq, ↓reduceIte, ZMod.natCast_mod]
  have h : a % q ≤ q := (Nat.mod_lt _ (Nat.pos_of_ne_zero hq)).le
  rw [Nat.cast_sub h, ZMod.natCast_self, ZMod.natCast_mod]
  ring

theorem toV_axpy {q : ℕ} (hq : q ≠ 0) (c : ℕ) (x y : List ℕ) (hl : x.length = y.length) :
    toV q (axpy q c x y) = toV q x - (c : ZMod q) • toV q y := by
  unfold axpy
  rw [toV_zip_map x y hl (fun a b => addq q a (mulq q (negq q c) b))
    (fun a b => a - (c : ZMod q) * b)
    (fun a b => by rw [cast_addq hq, cast_mulq hq, cast_negq hq]; ring) (by simp)]
  funext i; simp [smul_eq_mul]

theorem toV_smul {q : ℕ} (hq : q ≠ 0) (c : ℕ) (x : List ℕ) :
    toV q (smul q c x) = (c : ZMod q) • toV q x := by
  funext i
  have h0 : (0 : ℕ) = mulq q c 0 := by simp [mulq]
  simp only [toV, smul, Pi.smul_apply, smul_eq_mul]
  rw [h0, List.getD_map, ← h0, cast_mulq hq]

theorem length_axpy (q c : ℕ) (x y : List ℕ) (h : x.length = y.length) :
    (axpy q c x y).length = x.length := by simp [axpy, h]

theorem length_smul (q c : ℕ) (x : List ℕ) : (smul q c x).length = x.length := by simp [smul]

theorem axpy_lt {q : ℕ} (hq : 0 < q) (c : ℕ) (x y : List ℕ) :
    ∀ a ∈ axpy q c x y, a < q := by
  intro a ha
  unfold axpy at ha
  obtain ⟨p, _, rfl⟩ := List.mem_map.1 ha
  simp [addq, hq.ne', Nat.mod_lt _ hq]

theorem smul_lt {q : ℕ} (hq : 0 < q) (c : ℕ) (x : List ℕ) :
    ∀ a ∈ smul q c x, a < q := by
  intro a ha
  unfold smul at ha
  obtain ⟨b, _, rfl⟩ := List.mem_map.1 ha
  simp [mulq, hq.ne', Nat.mod_lt _ hq]

theorem axpy_getD_zero {q : ℕ} (hq : 0 < q) (c : ℕ) (x y : List ℕ) (j : ℕ)
    (hx : j < x.length) (hy : j < y.length)
    (hx0 : x.getD j 0 < q) (hy0 : y.getD j 0 = 0) :
    (axpy q c x y).getD j 0 = x.getD j 0 := by
  have hj : j < (x.zip y).length := by rw [List.length_zip, lt_min_iff]; exact ⟨hx, hy⟩
  unfold axpy
  rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hj), List.getElem_map, List.getElem_zip]
  simp only [addq, mulq, hq.ne', beq_iff_eq, ↓reduceIte]
  rw [← List.getD_eq_getElem _ 0 hy, hy0, Nat.mul_zero, Nat.zero_mod, Nat.add_zero,
      ← List.getD_eq_getElem _ 0 hx]
  exact Nat.mod_eq_of_lt hx0

def Shape (d e : ℕ) (B : List Row) : Prop :=
  ∀ r ∈ B, r.2.1.length = d ∧ r.2.2.length = e ∧ r.1 < d

def EntriesLt (q : ℕ) (B : List Row) : Prop :=
  ∀ r ∈ B, (∀ a ∈ r.2.1, a < q) ∧ (∀ a ∈ r.2.2, a < q)

def Echelon (q : ℕ) : List Row → Prop
  | [] => True
  | r :: B => toV q r.2.1 r.1 = 1 ∧ (∀ r' ∈ B, toV q r'.2.1 r.1 = 0) ∧ Echelon q B

def vecs (q : ℕ) (B : List Row) : Set (ℕ → ZMod q) := {v | ∃ r ∈ B, v = toV q r.2.1}

def PayOK {q : ℕ} (L : (ℕ → ZMod q) →ₗ[ZMod q] (ℕ → ZMod q)) (B : List Row) : Prop :=
  ∀ r ∈ B, toV q r.2.1 = L (toV q r.2.2)

theorem vecs_cons (q : ℕ) (r : Row) (B : List Row) :
    vecs q (r :: B) = insert (toV q r.2.1) (vecs q B) := by
  ext v; simp [vecs, eq_comm]

theorem length_redStep (q : ℕ) {d e : ℕ} (xw : List ℕ × List ℕ) (r : Row)
    (hx : xw.1.length = d) (hw : xw.2.length = e) (hr : r.2.1.length = d ∧ r.2.2.length = e) :
    (redStep q xw r).1.length = d ∧ (redStep q xw r).2.length = e := by
  simp only [redStep]
  exact ⟨by rw [length_axpy _ _ _ _ (by rw [hx, hr.1])]; exact hx,
    by rw [length_axpy _ _ _ _ (by rw [hw, hr.2])]; exact hw⟩

theorem length_reduce (q : ℕ) {d e : ℕ} (B : List Row) (hB : Shape d e B) (xw : List ℕ × List ℕ)
    (hx : xw.1.length = d) (hw : xw.2.length = e) :
    (reduce q B xw).1.length = d ∧ (reduce q B xw).2.length = e := by
  induction B generalizing xw with
  | nil => exact ⟨hx, hw⟩
  | cons r B ih =>
    have hr := hB r (List.mem_cons_self ..)
    have h1 := length_redStep q xw r hx hw ⟨hr.1, hr.2.1⟩
    exact ih (fun r' hr' => hB r' (List.mem_cons_of_mem _ hr')) _ h1.1 h1.2

theorem reduce_lt {q : ℕ} (hq : 0 < q) (B : List Row) (xw : List ℕ × List ℕ)
    (hxlt : ∀ a ∈ xw.1, a < q) (hwlt : ∀ a ∈ xw.2, a < q) :
    (∀ a ∈ (reduce q B xw).1, a < q) ∧ (∀ a ∈ (reduce q B xw).2, a < q) := by
  induction B generalizing xw with
  | nil => exact ⟨hxlt, hwlt⟩
  | cons r B ih =>
    simp only [reduce, List.foldl_cons]
    exact ih (redStep q xw r) (axpy_lt hq _ _ _) (axpy_lt hq _ _ _)

theorem reduce_pay_preserves {q : ℕ} (hq : 0 < q) {d e : ℕ} (B : List Row) (hB : Shape d e B)
    (j : ℕ) (hj : j < e) (hBj : ∀ r ∈ B, r.2.2.getD j 0 = 0)
    (xw : List ℕ × List ℕ) (hx : xw.1.length = d) (hw : xw.2.length = e)
    (hxwj : xw.2.getD j 0 < q) :
    (reduce q B xw).2.getD j 0 = xw.2.getD j 0 := by
  induction B generalizing xw with
  | nil => exact rfl
  | cons r B ih =>
    have hr := hB r (List.mem_cons_self ..)
    have h1 := length_redStep q xw r hx hw ⟨hr.1, hr.2.1⟩
    have hstep : (redStep q xw r).2.getD j 0 = xw.2.getD j 0 :=
      axpy_getD_zero hq _ xw.2 r.2.2 j (by omega) (by omega) hxwj (hBj r (List.mem_cons_self ..))
    have hlt : (redStep q xw r).2.getD j 0 < q := by rw [hstep]; exact hxwj
    have h2 := ih (fun r' hr' => hB r' (List.mem_cons_of_mem _ hr'))
      (fun r' hr' => hBj r' (List.mem_cons_of_mem _ hr')) _ h1.1 h1.2 hlt
    change (B.foldl (redStep q) (redStep q xw r)).2.getD j 0 = xw.2.getD j 0
    exact h2.trans hstep

theorem reduce_spec {q : ℕ} (hq : q ≠ 0) {d e : ℕ} (L : (ℕ → ZMod q) →ₗ[ZMod q] (ℕ → ZMod q))
    (B : List Row) (hB : Shape d e B) (hP : PayOK L B) (xw : List ℕ × List ℕ)
    (hx : xw.1.length = d) (hw : xw.2.length = e) :
    toV q xw.1 - toV q (reduce q B xw).1 ∈ Submodule.span (ZMod q) (vecs q B) ∧
      toV q (reduce q B xw).1 - L (toV q (reduce q B xw).2) = toV q xw.1 - L (toV q xw.2) := by
  induction B generalizing xw with
  | nil => simp [reduce]
  | cons r B ih =>
    have hr := hB r (List.mem_cons_self ..)
    have hl := length_redStep q xw r hx hw ⟨hr.1, hr.2.1⟩
    obtain ⟨h1, h2⟩ := ih (fun r' hr' => hB r' (List.mem_cons_of_mem _ hr'))
      (fun r' hr' => hP r' (List.mem_cons_of_mem _ hr')) (redStep q xw r) hl.1 hl.2
    have hstep1 : toV q (redStep q xw r).1 =
        toV q xw.1 - ((xw.1.getD r.1 0 : ℕ) : ZMod q) • toV q r.2.1 :=
      toV_axpy hq _ _ _ (by rw [hx, hr.1])
    have hstep2 : toV q (redStep q xw r).2 =
        toV q xw.2 - ((xw.1.getD r.1 0 : ℕ) : ZMod q) • toV q r.2.2 :=
      toV_axpy hq _ _ _ (by rw [hw, hr.2.1])
    have hPr := hP r (List.mem_cons_self ..)
    simp only [reduce, List.foldl_cons] at h1 h2 ⊢
    constructor
    · have : toV q xw.1 - toV q (List.foldl (redStep q) (redStep q xw r) B).1 =
          ((xw.1.getD r.1 0 : ℕ) : ZMod q) • toV q r.2.1 +
            (toV q (redStep q xw r).1 - toV q (List.foldl (redStep q) (redStep q xw r) B).1) := by
        rw [hstep1]; abel
      rw [this, vecs_cons]
      refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _))) ?_
      exact Submodule.span_mono (Set.subset_insert _ _) h1
    · rw [h2, hstep1, hstep2, map_sub, map_smul, ← hPr]; abel

theorem reduce_keeps_zero {q : ℕ} (hq : q ≠ 0) {d e : ℕ} (B : List Row) (hB : Shape d e B) (p : ℕ)
    (hz : ∀ r ∈ B, toV q r.2.1 p = 0) (xw : List ℕ × List ℕ)
    (hx : xw.1.length = d) (hw : xw.2.length = e) (h0 : toV q xw.1 p = 0) :
    toV q (reduce q B xw).1 p = 0 := by
  induction B generalizing xw with
  | nil => exact h0
  | cons r B ih =>
    have hr := hB r (List.mem_cons_self ..)
    have hl := length_redStep q xw r hx hw ⟨hr.1, hr.2.1⟩
    simp only [reduce, List.foldl_cons]
    apply ih (fun r' hr' => hB r' (List.mem_cons_of_mem _ hr'))
      (fun r' hr' => hz r' (List.mem_cons_of_mem _ hr')) _ hl.1 hl.2
    have : toV q (redStep q xw r).1 =
        toV q xw.1 - ((xw.1.getD r.1 0 : ℕ) : ZMod q) • toV q r.2.1 :=
      toV_axpy hq _ _ _ (by rw [hx, hr.1])
    rw [this]
    simp [h0, hz r (List.mem_cons_self ..)]

theorem reduce_pivots {q : ℕ} (hq : q ≠ 0) {d e : ℕ} (B : List Row) (hB : Shape d e B)
    (hE : Echelon q B) (xw : List ℕ × List ℕ) (hx : xw.1.length = d) (hw : xw.2.length = e) :
    ∀ r ∈ B, toV q (reduce q B xw).1 r.1 = 0 := by
  induction B generalizing xw with
  | nil => simp
  | cons r B ih =>
    obtain ⟨hone, hzero, hE'⟩ := hE
    have hr := hB r (List.mem_cons_self ..)
    have hl := length_redStep q xw r hx hw ⟨hr.1, hr.2.1⟩
    have hB' : Shape d e B := fun r' hr' => hB r' (List.mem_cons_of_mem _ hr')
    intro r' hr'
    simp only [reduce, List.foldl_cons]
    rcases List.mem_cons.1 hr' with rfl | hr'
    · apply reduce_keeps_zero hq B hB' r'.1 hzero _ hl.1 hl.2
      have : toV q (redStep q xw r').1 =
          toV q xw.1 - ((xw.1.getD r'.1 0 : ℕ) : ZMod q) • toV q r'.2.1 :=
        toV_axpy hq _ _ _ (by rw [hx, hr.1])
      rw [this]
      show toV q xw.1 r'.1 - ((xw.1.getD r'.1 0 : ℕ) : ZMod q) * toV q r'.2.1 r'.1 = 0
      rw [hone, mul_one]
      simp [toV]
    · exact ih hB' hE' _ hl.1 hl.2 r' hr'

theorem pivotOf_spec {q : ℕ} (hq : q ≠ 0) (x : List ℕ) (h : pivotOf q x < x.length) :
    ((x.getD (pivotOf q x) 0 : ℕ) : ZMod q) ≠ 0 := by
  have h2 : (x.getD (pivotOf q x) 0) % q ≠ 0 := by
    rw [List.getD_eq_getElem _ _ h]
    unfold pivotOf at h ⊢
    simpa [hq] using List.findIdx_getElem (w := h)
  intro h0
  apply h2
  rw [ZMod.natCast_eq_zero_iff] at h0
  exact Nat.mod_eq_zero_of_dvd h0

theorem pivotOf_none {q : ℕ} (hq : q ≠ 0) (x : List ℕ) (h : ¬ pivotOf q x < x.length) :
    toV q x = 0 := by
  funext i
  simp only [toV, Pi.zero_apply]
  by_cases hi : i < x.length
  · rw [List.getD_eq_getElem _ _ hi]
    have hlt : i < x.findIdx (fun a => if q == 0 then false else a % q != 0) := by
      unfold pivotOf at h; omega
    have := List.not_of_lt_findIdx hlt
    have h5 : x[i] % q = 0 := by simpa [hq] using this
    rw [ZMod.natCast_eq_zero_iff]
    exact Nat.dvd_of_mod_eq_zero h5
  · rw [List.getD_eq_default _ _ (by omega)]; simp

theorem invq_spec {q : ℕ} [Fact q.Prime] (hq2 : 2 ≤ q) (a : ℕ) (ha : (a : ZMod q) ≠ 0) :
    ((invq (List.range q) q a : ℕ) : ZMod q) * a = 1 := by
  have hq0 : q ≠ 0 := by omega
  let x : ℕ := ((a : ZMod q)⁻¹).val
  have hx_lt : x < q := ZMod.val_lt _
  have hx_mul : (a : ZMod q) * (x : ZMod q) = 1 := by
    dsimp [x]
    rw [ZMod.natCast_zmod_val, mul_inv_cancel₀ ha]
  have hmem : ∃ y ∈ List.range q, ((a * y) % q == 1) = true := by
    refine ⟨x, List.mem_range.2 hx_lt, ?_⟩
    rw [beq_iff_eq]
    have hc : ((a * x : ℕ) : ZMod q) = (1 : ZMod q) := by simpa [Nat.cast_mul] using hx_mul
    have hval := congrArg ZMod.val hc
    rw [ZMod.val_natCast, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega : 1 < q)] at hval
    exact hval
  have hidx_lt : (List.range q).findIdx (fun y => (a * y) % q == 1) < (List.range q).length :=
    List.findIdx_lt_length.2 hmem
  have hget := List.findIdx_getElem (w := hidx_lt)
  simp only [beq_iff_eq, List.getElem_range] at hget
  unfold invq
  simp only [hq0, beq_iff_eq, ↓reduceIte]
  set r := (List.range q).findIdx (fun y => (a * y) % q == 1)
  have hc : ((r * a : ℕ) : ZMod q) = ((a * r : ℕ) : ZMod q) := by rw [mul_comm]
  rw [← Nat.cast_mul, mul_comm r a, ← ZMod.natCast_mod, hget, Nat.cast_one]

theorem echelon_append (q : ℕ) (B : List Row) (r : Row) (hE : Echelon q B)
    (h0 : ∀ r' ∈ B, toV q r.2.1 r'.1 = 0) (h1 : toV q r.2.1 r.1 = 1) :
    Echelon q (B ++ [r]) := by
  induction B with
  | nil => exact ⟨h1, by simp, trivial⟩
  | cons r' B ih =>
    obtain ⟨a, b, c⟩ := hE
    refine ⟨a, ?_, ih c (fun r'' hr'' => h0 r'' (List.mem_cons_of_mem _ hr''))⟩
    intro r'' hr''
    rcases List.mem_append.1 hr'' with h | h
    · exact b r'' h
    · simp only [List.mem_singleton] at h; subst h; exact h0 r' (List.mem_cons_self ..)

theorem echelon_head_one {q : ℕ} : ∀ {C : List Row}, Echelon q C → ∀ r ∈ C, toV q r.2.1 r.1 = 1
  | [], _, _, h => by simp at h
  | r :: C, ⟨h1, _, hC⟩, r', hr' => by
    rcases List.mem_cons.1 hr' with rfl | hr'
    · exact h1
    · exact echelon_head_one hC r' hr'

theorem echelon_pivots_nodup {q : ℕ} (hq : 2 ≤ q) {d e : ℕ} (B : List Row)
    (hB : Shape d e B) (hE : Echelon q B) : (B.map Prod.fst).Nodup ∧ B.length ≤ d := by
  have _ : NeZero q := ⟨by omega⟩
  have hnodup : ∀ C : List Row, Echelon q C → (C.map Prod.fst).Nodup := by
    intro C hC
    induction C with
    | nil => simp
    | cons r C ih =>
      obtain ⟨_, hzero, hC'⟩ := hC
      rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih hC'⟩
      intro hmem
      obtain ⟨r', hr', hp⟩ := List.mem_map.1 hmem
      have hz := hzero r' hr'
      have h1 := echelon_head_one hC' r' hr'
      rw [hp, hz] at h1
      have hv := congrArg ZMod.val h1
      rw [ZMod.val_zero, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega : 1 < q)] at hv
      omega
  have hnd := hnodup B hE
  refine ⟨hnd, ?_⟩
  have hsub : ∀ p ∈ B.map Prod.fst, p ∈ (Finset.range d : Finset ℕ) := by
    intro p hp
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hp
    exact Finset.mem_range.2 (hB r hr).2.2
  have hcard : (B.map Prod.fst).length ≤ (Finset.range d).card := by
    rw [← List.toFinset_card_of_nodup hnd]
    exact Finset.card_le_card (fun p hp => hsub p (List.mem_toFinset.1 hp))
  simpa using hcard

noncomputable def W_linearMap (q e : ℕ) (W_list : List (List ℕ)) :
    (ℕ → ZMod q) →ₗ[ZMod q] (ℕ → ZMod q) where
  toFun c j := ∑ k ∈ Finset.range e, c k * toV q (W_list.getD k []) j
  map_add' c₁ c₂ := by
    funext j
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' s c := by
    funext j
    simp [Finset.mul_sum, smul_eq_mul, mul_assoc]

theorem W_linearMap_basis {q e : ℕ} (W_list : List (List ℕ)) (k : ℕ) (hk : k < e) :
    let e_k := (List.range e).map (fun j => if j == k then 1 else 0)
    W_linearMap q e W_list (toV q e_k) = toV q (W_list.getD k []) := by
  intro e_k
  funext j
  change ∑ i ∈ Finset.range e, toV q e_k i * toV q (W_list.getD i []) j =
    toV q (W_list.getD k []) j
  have hterm : ∀ i ∈ Finset.range e, toV q e_k i = if i = k then (1 : ZMod q) else 0 := by
    intro i hi
    rw [Finset.mem_range] at hi
    dsimp only [toV, e_k]
    rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map, List.getElem_range]
    split_ifs <;> simp_all
  rw [Finset.sum_congr rfl (fun i hi => by rw [hterm i hi])]
  simp [hk]

def DepInv (q d e : ℕ) (W_list : List (List ℕ)) (k : ℕ) (st : DepState) : Prop :=
  if st.2.1 then
    st.1 = [] ∧ st.2.2.length = e ∧ (∀ a ∈ st.2.2, a < q) ∧
    W_linearMap q e W_list (toV q st.2.2) = 0 ∧
    (∃ k₀ < k, st.2.2.getD k₀ 0 = 1)
  else
    st.1.length = k ∧ Shape d e st.1 ∧ Echelon q st.1 ∧ EntriesLt q st.1 ∧
    PayOK (W_linearMap q e W_list) st.1 ∧
    (∀ r ∈ st.1, ∀ j, k ≤ j → r.2.2.getD j 0 = 0) ∧ st.2.2 = []

theorem depStep_preserves {q d e L : ℕ} [Fact q.Prime] (hq : 3 ≤ q) (hqL : q ≤ L) (heL : e ≤ L)
    (W_list : List (List ℕ)) (hWlen : W_list.length = e)
    (hW : ∀ k < e, (W_list.getD k []).length = d ∧ ∀ a ∈ W_list.getD k [], a < q)
    (k : ℕ) (hk : k < e) (st : DepState) (hst : DepInv q d e W_list k st) :
    DepInv q d e W_list (k + 1) (depStep (List.range e) (List.range q) q d W_list st k) := by
  have hq0 : q ≠ 0 := by omega
  have hqpos : 0 < q := by omega
  have hq2 : 2 ≤ q := by omega
  have heRange : (List.range L).take e = List.range e := by rw [List.take_range, min_eq_left heL]
  have hqRange : (List.range L).take q = List.range q := by rw [List.take_range, min_eq_left hqL]
  unfold depStep
  cases hdone : st.2.1
  · simp only [DepInv, hdone] at hst
    rcases hst with ⟨hstlen, hsh, hech, hent, hpay, hbef, h22⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    set e_k := (List.range e).map (fun j => if j == k then 1 else 0)
    set W_k := W_list.getD k []
    set r := reduce q st.1 (W_k, e_k)
    have hWk := hW k hk
    have he_k_len : e_k.length = e := by simp [e_k]
    have he_k_lt : ∀ a ∈ e_k, a < q := by
      intro a ha
      obtain ⟨j, _, rfl⟩ := List.mem_map.1 ha
      split_ifs <;> omega
    have hrlen := length_reduce q st.1 hsh (W_k, e_k) hWk.1 he_k_len
    have hrlt := reduce_lt hqpos st.1 (W_k, e_k) hWk.2 he_k_lt
    obtain ⟨hspec1, hspec2⟩ := reduce_spec hq0 (W_linearMap q e W_list) st.1 hsh hpay
      (W_k, e_k) hWk.1 he_k_len
    have hWk_pay : toV q W_k = W_linearMap q e W_list (toV q e_k) :=
      (W_linearMap_basis W_list k hk).symm
    have hr_pay : toV q r.1 = W_linearMap q e W_list (toV q r.2) := by
      rw [hWk_pay, sub_self] at hspec2
      exact sub_eq_zero.1 hspec2
    have hpiv := reduce_pivots hq0 st.1 hsh hech (W_k, e_k) hWk.1 he_k_len
    by_cases hp : pivotOf q r.1 < r.1.length
    · set p := pivotOf q r.1
      set c := invq (List.range q) q (r.1.getD p 0)
      have hne := pivotOf_spec hq0 r.1 hp
      have hc : ((c : ℕ) : ZMod q) * ((r.1.getD p 0 : ℕ) : ZMod q) = 1 := invq_spec hq2 _ hne
      have hv : toV q (smul q c r.1) = (c : ZMod q) • toV q r.1 := toV_smul hq0 _ _
      have hu : toV q (smul q c r.2) = (c : ZMod q) • toV q r.2 := toV_smul hq0 _ _
      set newRow : Row := (p, smul q c r.1, smul q c r.2)
      have hsh' : Shape d e (st.1 ++ [newRow]) := by
        intro row hrow
        rcases List.mem_append.1 hrow with h | h
        · exact hsh row h
        · simp only [List.mem_singleton] at h; subst h
          exact ⟨by rw [length_smul, hrlen.1], by rw [length_smul, hrlen.2], by rw [← hrlen.1]; exact hp⟩
      have hech' : Echelon q (st.1 ++ [newRow]) :=
        echelon_append q st.1 newRow hech (fun r' hr' => by
          have hr'0 : toV q r.1 r'.1 = 0 := hpiv r' hr'
          simp only [newRow]; rw [hv]; simp [hr'0])
          (by simp only [newRow]; rw [hv]; simp only [Pi.smul_apply, smul_eq_mul]; exact hc)
      have hnodup := echelon_pivots_nodup hq2 (st.1 ++ [newRow]) hsh' hech'
      have hent' : EntriesLt q (st.1 ++ [newRow]) := by
        intro row hrow
        rcases List.mem_append.1 hrow with h | h
        · exact hent row h
        · simp only [List.mem_singleton] at h; subst h
          exact ⟨smul_lt hqpos _ _, smul_lt hqpos _ _⟩
      have hok : okDep q W_list.length d (st.1 ++ [newRow], false, []) = true := by
        unfold okDep
        rw [hWlen]
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, and_assoc]
        refine ⟨hnodup.2, fun row hrow => ?_, by simp, by simp⟩
        have hs := hsh' row hrow
        have he := hent' row hrow
        exact ⟨hs.2.2.le, hs.1.le, hs.2.1.le, fun a ha => (he.1 a ha).le,
          fun a ha => (he.2 a ha).le⟩
      simp only [hp, ↓reduceIte, hok]
      refine ⟨by simp [hstlen], hsh', hech', hent', ?_, ?_, rfl⟩
      · intro row hrow
        rcases List.mem_append.1 hrow with h | h
        · exact hpay row h
        · simp only [List.mem_singleton] at h; subst h
          simp only [newRow, hv, hu, map_smul, hr_pay]
      · intro row hrow j hj
        rcases List.mem_append.1 hrow with h | h
        · exact hbef row h j (by omega)
        · simp only [List.mem_singleton] at h; subst h
          have hr2len : r.2.length = e := hrlen.2
          by_cases hje : j < e
          · have hekj : e_k.getD j 0 = 0 := by
              dsimp only [e_k]
              rw [List.getD_eq_getElem _ _ (by simp [hje]), List.getElem_map, List.getElem_range]
              simp [show (j == k) = false by rw [beq_eq_false_iff_ne]; omega]
            have hekj_lt : e_k.getD j 0 < q := by omega
            have hr2_zero : r.2.getD j 0 = 0 := by
              have hpr := reduce_pay_preserves hqpos st.1 hsh j hje
                (fun r' hr' => hbef r' hr' j (by omega)) (W_k, e_k) hWk.1 he_k_len hekj_lt
              rw [hpr, hekj]
            rw [List.getD_eq_getElem _ _ (by simp [newRow, length_smul, hr2len, hje])]
            simp only [newRow, smul, List.getElem_map, mulq, hq0, beq_iff_eq, ↓reduceIte]
            rw [← List.getD_eq_getElem _ 0 (by rw [hr2len]; exact hje), hr2_zero, Nat.mul_zero, Nat.zero_mod]
          · rw [List.getD_eq_default _ _ (by simp [newRow, length_smul]; omega)]
    · have hz := pivotOf_none hq0 r.1 hp
      have hLr2 : W_linearMap q e W_list (toV q r.2) = 0 := by
        rw [← hr_pay, hz]
      have hk0 : r.2.getD k 0 = 1 := by
        have hekk : e_k.getD k 0 = 1 := by
          dsimp only [e_k]
          rw [List.getD_eq_getElem _ _ (by simp [hk]), List.getElem_map, List.getElem_range]
          simp
        have hpr := reduce_pay_preserves hqpos st.1 hsh k hk
          (fun r' hr' => hbef r' hr' k le_rfl) (W_k, e_k) hWk.1 he_k_len (by show e_k.getD k 0 < q; omega)
        rw [hpr, hekk]
      have hr2len : r.2.length = e := hrlen.2
      have hok : okDep q W_list.length d ([], true, r.2) = true := by
        unfold okDep
        rw [hWlen]
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.length_nil, Nat.zero_le,
          List.all_nil, and_self, List.all_eq_true, true_and]
        exact ⟨hr2len.le, fun a ha => (hrlt.2 a ha).le⟩
      simp only [hp, ↓reduceIte, hok]
      rw [DepInv, if_pos rfl]
      exact ⟨rfl, hr2len, hrlt.2, hLr2, ⟨k, by omega, hk0⟩⟩
  · simp only [DepInv, hdone] at hst
    rcases hst with ⟨h1, hlen, hlt, hW0, hk0⟩
    have hok : okDep q W_list.length d st = true := by
      unfold okDep
      rw [hWlen, h1]
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.length_nil, Nat.zero_le,
        List.all_nil, and_self, List.all_eq_true, true_and]
      exact ⟨hlen.le, fun a ha => (hlt a ha).le⟩
    simp only [↓reduceIte, hok]
    rw [DepInv, if_pos hdone]
    exact ⟨h1, hlen, hlt, hW0, hk0.imp fun k₀ ⟨hkl, hkeq⟩ => ⟨by omega, hkeq⟩⟩

theorem findDep_spec {q d e L : ℕ} [Fact q.Prime] (hq : 3 ≤ q) (hqL : q ≤ L) (heL : e ≤ L)
    (hd0 : 0 < d) (hde : d < e) (W_list : List (List ℕ)) (hWlen : W_list.length = e)
    (hW : ∀ k < e, (W_list.getD k []).length = d ∧ ∀ a ∈ W_list.getD k [], a < q) :
    let dep := findDep (List.range L) (List.range q) q W_list
    dep.length = e ∧ (∀ a ∈ dep, a < q) ∧
    (∀ j < d, ∑ k ∈ Finset.range e, ((dep.getD k 0 : ℕ) : ZMod q) * toV q (W_list.getD k []) j = 0) ∧
    (∃ k₀ < e, dep.getD k₀ 0 = 1) := by
  have heRange : (List.range L).take W_list.length = List.range e := by
    rw [hWlen, List.take_range, min_eq_left heL]
  have hd_eq : (W_list.getD 0 []).length = d := (hW 0 (by omega)).1
  have hprefix : ∀ t ≤ e,
      DepInv q d e W_list t ((List.range t).foldl (depStep (List.range e) (List.range q) q d W_list) ([], false, [])) := by
    intro t ht
    induction t with
    | zero =>
      simp [DepInv, Shape, Echelon, EntriesLt, PayOK]
    | succ t ih =>
      rw [List.range_succ, List.foldl_concat]
      exact depStep_preserves hq hqL heL W_list hWlen hW t (by omega) _ (ih (by omega))
  have hfinal := hprefix e le_rfl
  set st := (List.range e).foldl (depStep (List.range e) (List.range q) q d W_list) ([], false, [])
  have hdone : st.2.1 = true := by
    by_contra hf
    have hf' : st.2.1 = false := Bool.eq_false_iff.2 hf
    simp only [DepInv, hf', Bool.false_eq_true, ↓reduceIte] at hfinal
    have hle := (echelon_pivots_nodup (by omega : 2 ≤ q) st.1 hfinal.2.1 hfinal.2.2.1).2
    omega
  simp only [DepInv, hdone, ↓reduceIte] at hfinal
  rcases hfinal with ⟨_, hlen, hlt, hW0, k₀, hk0_lt, hk0_eq⟩
  have hdep : findDep (List.range L) (List.range q) q W_list = st.2.2 := by
    unfold findDep
    rw [heRange, hd_eq]
  rw [hdep]
  refine ⟨hlen, hlt, ?_, k₀, hk0_lt, hk0_eq⟩
  intro j _
  exact congrFun hW0 j

end Echelon

/-! ## Level Loop Invariant & Preservation -/

section LevelLoop

abbrev Gq (q : ℕ) := {x : ZMod q // x ≠ 0}

def idxOfA (q ℓ : ℕ) (a : Fin ℓ → Gq q) : ℕ :=
  (List.finRange ℓ).foldl (fun acc j => acc * (q - 1) + ((a j).1.val - 1)) 0

theorem foldl_base_shift {α : Type*} (base : ℕ) (L : List α) (d : α → ℕ) (acc : ℕ) :
    L.foldl (fun c x => c * base + d x) acc =
      acc * base ^ L.length + L.foldl (fun c x => c * base + d x) 0 := by
  induction L generalizing acc with
  | nil => simp
  | cons x L ih =>
    simp only [List.foldl_cons, List.length_cons, zero_mul, zero_add]
    rw [ih (acc * base + d x), ih (d x)]
    rw [pow_succ']
    ring

theorem foldl_base_lt {α : Type*} (base : ℕ) (hbase : 0 < base) (L : List α) (d : α → ℕ)
    (hd : ∀ x ∈ L, d x < base) :
    L.foldl (fun c x => c * base + d x) 0 < base ^ L.length := by
  induction L with
  | nil => simp
  | cons x L ih =>
    simp only [List.foldl_cons, zero_mul, zero_add, List.length_cons]
    rw [foldl_base_shift]
    have hx : d x < base := hd x List.mem_cons_self
    have hih := ih (fun y hy => hd y (List.mem_cons_of_mem _ hy))
    have hpow : 0 < base ^ L.length := Nat.pow_pos hbase
    calc d x * base ^ L.length + L.foldl (fun c x => c * base + d x) 0
        < d x * base ^ L.length + base ^ L.length := by omega
      _ = (d x + 1) * base ^ L.length := by ring
      _ ≤ base * base ^ L.length := Nat.mul_le_mul_right _ hx
      _ = base ^ (L.length + 1) := by rw [pow_succ']

theorem val_pred_lt {q : ℕ} [Fact q.Prime] (hq : 2 ≤ q) (s : Gq q) :
    1 ≤ s.1.val ∧ s.1.val - 1 < q - 1 := by
  have hlt : s.1.val < q := ZMod.val_lt _
  have hpos : 0 < s.1.val := by
    by_contra h
    have hz : s.1.val = 0 := by omega
    apply s.2
    rw [← ZMod.natCast_zmod_val s.1, hz, Nat.cast_zero]
  omega

theorem idxOfA_lt {q : ℕ} [Fact q.Prime] (hq : 3 ≤ q) (ℓ : ℕ) (a : Fin ℓ → Gq q) :
    idxOfA q ℓ a < A_fn q ℓ := by
  unfold idxOfA A_fn
  have hlt := foldl_base_lt (q - 1) (by omega) (List.finRange ℓ) (fun j => (a j).1.val - 1)
    (fun j _ => (val_pred_lt (by omega) (a j)).2)
  simpa using hlt

theorem idxOfA_cons {q : ℕ} (ℓ : ℕ) (s : Gq q) (a : Fin ℓ → Gq q) :
    idxOfA q (ℓ + 1) (Fin.cons s a) = (s.1.val - 1) * A_fn q ℓ + idxOfA q ℓ a := by
  unfold idxOfA A_fn
  rw [List.finRange_succ, List.foldl_cons, List.foldl_map]
  simp only [Fin.cons_zero, Fin.cons_succ, zero_mul, zero_add]
  rw [foldl_base_shift, List.length_finRange]

theorem idxOfA_all_one {q : ℕ} [Fact q.Prime] (hq : 2 ≤ q) (ℓ : ℕ) :
    idxOfA q ℓ (fun _ => ⟨1, one_ne_zero⟩) = 0 := by
  induction ℓ with
  | zero => simp [idxOfA]
  | succ ℓ ih =>
    have hcons : (fun _ : Fin (ℓ + 1) => (⟨1, one_ne_zero⟩ : Gq q)) =
        Fin.cons ⟨1, one_ne_zero⟩ (fun _ => ⟨1, one_ne_zero⟩) := by
      funext i; cases i using Fin.cases <;> rfl
    rw [hcons, idxOfA_cons, ih]
    have hv : (1 : ZMod q).val = 1 := by
      rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)]
    simp [hv]

theorem idxOfA_inj {q : ℕ} [Fact q.Prime] (hq : 3 ≤ q) :
    ∀ ℓ (a b : Fin ℓ → Gq q), idxOfA q ℓ a = idxOfA q ℓ b → a = b := by
  intro ℓ
  induction ℓ with
  | zero => intro a b _; funext i; exact i.elim0
  | succ ℓ ih =>
    intro a b hab
    have ha : a = Fin.cons (a 0) (Fin.tail a) := (Fin.cons_self_tail a).symm
    have hb : b = Fin.cons (b 0) (Fin.tail b) := (Fin.cons_self_tail b).symm
    rw [ha, hb, idxOfA_cons, idxOfA_cons] at hab
    have hta := idxOfA_lt hq ℓ (Fin.tail a)
    have htb := idxOfA_lt hq ℓ (Fin.tail b)
    have hdiv : (a 0).1.val - 1 = (b 0).1.val - 1 := by
      have hA : 0 < A_fn q ℓ := A_fn_pos hq ℓ
      have h1 := congrArg (· / A_fn q ℓ) hab
      rw [Nat.add_comm _ (idxOfA q ℓ (Fin.tail a)), Nat.add_comm _ (idxOfA q ℓ (Fin.tail b)),
        Nat.add_mul_div_right _ _ hA, Nat.add_mul_div_right _ _ hA,
        Nat.div_eq_of_lt hta, Nat.div_eq_of_lt htb, zero_add, zero_add] at h1
      exact h1
    have ha0 : 1 ≤ (a 0).1.val := (val_pred_lt (by omega) (a 0)).1
    have hb0 : 1 ≤ (b 0).1.val := (val_pred_lt (by omega) (b 0)).1
    have hval0 : (a 0).1.val = (b 0).1.val := by omega
    have h0 : a 0 = b 0 := by
      apply Subtype.ext
      rw [← ZMod.natCast_zmod_val (a 0).1, ← ZMod.natCast_zmod_val (b 0).1, hval0]
    have htail : idxOfA q ℓ (Fin.tail a) = idxOfA q ℓ (Fin.tail b) := by
      rw [hdiv] at hab; omega
    rw [ha, hb, h0, ih _ _ htail]

theorem nodup_flatMap_inj {α β : Type*} {l : List α} {f : α → List β}
    (hl : l.Nodup) (hf : ∀ a ∈ l, (f a).Nodup)
    (hinj : ∀ a₁ ∈ l, ∀ a₂ ∈ l, ∀ b, b ∈ f a₁ → b ∈ f a₂ → a₁ = a₂) :
    (l.flatMap f).Nodup := by
  rw [List.nodup_flatMap]
  exact ⟨hf, hl.imp_of_mem (fun ha₁ ha₂ hne b hb₁ hb₂ => hne (hinj _ ha₁ _ ha₂ b hb₁ hb₂))⟩

theorem flatten_nodup_mem {α : Type*} (L : List (List α)) (hL : L.flatten.Nodup) :
    ∀ i < L.length, (L.getD i []).Nodup := by
  induction L with
  | nil => intro i hi; simp at hi
  | cons l L ih =>
    intro i hi
    simp only [List.flatten_cons, List.nodup_append] at hL
    rcases i with _ | i
    · simpa using hL.1
    · simpa using ih hL.2.1 i (by simpa using hi)

theorem flatten_nodup_disjoint {α : Type*} (L : List (List α)) (hL : L.flatten.Nodup) :
    ∀ i < L.length, ∀ j < L.length, i ≠ j → List.Disjoint (L.getD i []) (L.getD j []) := by
  induction L with
  | nil => intro i hi; simp at hi
  | cons l L ih =>
    intro i hi j hj hij
    simp only [List.flatten_cons, List.nodup_append] at hL
    have hsub : ∀ k < L.length, ∀ x ∈ L.getD k [], x ∈ L.flatten := by
      intro k hk x hx
      rw [List.mem_flatten]
      refine ⟨L.getD k [], ?_, hx⟩
      rw [List.getD_eq_getElem _ _ hk]
      exact List.getElem_mem hk
    rcases i with _ | i <;> rcases j with _ | j
    · exact absurd rfl hij
    · intro x hxi hxj
      exact hL.2.2 x (by simpa using hxi) x (hsub j (by simpa using hj) x (by simpa using hxj)) rfl
    · intro x hxi hxj
      exact hL.2.2 x (by simpa using hxj) x (hsub i (by simpa using hi) x (by simpa using hxi)) rfl
    · simpa using ih hL.2.1 i (by simpa using hi) j (by simpa using hj) (by omega)

theorem nodup_flatMap_of_nodup_flatten {α : Type*} (L : List (List α)) (hL : L.flatten.Nodup)
    (idxs : List ℕ) (hI : idxs.Nodup) (hb : ∀ x ∈ idxs, x < L.length) :
    (idxs.flatMap (fun x => L.getD x [])).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨fun x hx => flatten_nodup_mem L hL x (hb x hx), ?_⟩
  exact hI.imp_of_mem (fun hx hy hne =>
    flatten_nodup_disjoint L hL _ (hb _ hx) _ (hb _ hy) hne)

theorem getD_flatten_eq {α : Type*} (L : List (List α)) (k : ℕ) (hL : ∀ l ∈ L, l.length = k)
    (dflt : α) (i j : ℕ) (hi : i < L.length) (hj : j < k) :
    L.flatten.getD (i * k + j) dflt = (L.getD i []).getD j dflt := by
  induction L generalizing i with
  | nil => simp at hi
  | cons l L ih =>
    have hl : l.length = k := hL l List.mem_cons_self
    rcases i with _ | i
    · simp only [zero_mul, zero_add, List.flatten_cons, List.getD_cons_zero]
      have hlt_app : j < (l ++ L.flatten).length := by rw [List.length_append, hl]; omega
      have hlt_l : j < l.length := by rw [hl]; exact hj
      rw [List.getD_eq_getElem _ _ hlt_app, List.getElem_append_left hlt_l,
        List.getD_eq_getElem _ _ hlt_l]
    · simp only [List.flatten_cons, List.getD_cons_succ]
      have hidx : (i + 1) * k + j = l.length + (i * k + j) := by rw [hl]; ring
      have hget : (l ++ L.flatten).getD (l.length + (i * k + j)) dflt =
          L.flatten.getD (i * k + j) dflt := by
        by_cases hlt : l.length + (i * k + j) < (l ++ L.flatten).length
        · have hlt2 : i * k + j < L.flatten.length := by rw [List.length_append] at hlt; omega
          rw [List.getD_eq_getElem _ _ hlt, List.getD_eq_getElem _ _ hlt2,
            List.getElem_append_right (by omega)]
          simp only [Nat.add_sub_cancel_left]
        · have hge : L.flatten.length ≤ i * k + j := by rw [List.length_append] at hlt; omega
          rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ hge]
      rw [hidx, hget]
      exact ih (fun l' hl' => hL l' (List.mem_cons_of_mem _ hl')) i (by simpa using hi)

theorem getD_drop_take {α : Type*} (l : List α) (s E k : ℕ) (dflt : α)
    (hk : k < E) (hsE : s * E + E ≤ l.length) :
    ((l.drop (s * E)).take E).getD k dflt = l.getD (s * E + k) dflt := by
  have hlt1 : k < ((l.drop (s * E)).take E).length := by
    rw [List.length_take, List.length_drop]; omega
  have hlt2 : s * E + k < l.length := by omega
  rw [List.getD_eq_getElem _ _ hlt1, List.getElem_take, List.getElem_drop,
    List.getD_eq_getElem _ _ hlt2]

theorem list_map_sum_eq_finset {α M : Type*} [DecidableEq α] [AddCommMonoid M]
    (l : List α) (hl : l.Nodup) (g : α → M) :
    (l.map g).sum = ∑ x ∈ l.toFinset, g x := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.sum_cons, List.toFinset_cons,
      Finset.sum_insert (by simpa using hl.1), ih hl.2]

theorem sum_Ico_dep {q E : ℕ} (hq : 1 ≤ q) (dep : List ℕ) (hdep_len : dep.length = E)
    (hdep_lt : ∀ a ∈ dep, a < q) (f : ℕ → ZMod q) :
    ∑ s ∈ Finset.Ico 1 q, (s : ZMod q) *
      (((List.range E).filter (fun k => dep.getD k 0 == s)).map f).sum =
    ∑ k ∈ Finset.range E, ((dep.getD k 0 : ℕ) : ZMod q) * f k := by
  let g : ℕ → ZMod q := fun sv => ∑ k ∈ (Finset.range E).filter (fun k => dep.getD k 0 = sv),
    ((dep.getD k 0 : ℕ) : ZMod q) * f k
  have hterm : ∀ s ∈ Finset.Ico 1 q,
      (s : ZMod q) * (((List.range E).filter (fun k => dep.getD k 0 == s)).map f).sum = g s := by
    intro s _
    rw [list_map_sum_eq_finset _ ((List.nodup_range : (List.range E).Nodup).filter _)]
    have hfs : ((List.range E).filter (fun k => dep.getD k 0 == s)).toFinset =
        (Finset.range E).filter (fun k => dep.getD k 0 = s) := by
      ext k; simp
    rw [hfs, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_filter] at hk
    rw [hk.2]
  rw [Finset.sum_congr rfl hterm]
  have hzero : g 0 = 0 :=
    Finset.sum_eq_zero fun k hk => by
      rw [Finset.mem_filter] at hk
      rw [hk.2]; simp
  have hsplit : insert 0 (Finset.Ico 1 q) = Finset.range q := by
    ext s; simp only [Finset.mem_insert, Finset.mem_Ico, Finset.mem_range]; omega
  rw [← zero_add (∑ s ∈ Finset.Ico 1 q, g s), ← hzero,
    ← Finset.sum_insert (show (0 : ℕ) ∉ Finset.Ico 1 q from by simp), hsplit]
  refine Finset.sum_fiberwise_of_maps_to (fun k hk => ?_) _
  rw [Finset.mem_range] at hk ⊢
  rw [List.getD_eq_getElem _ _ (by omega)]
  exact hdep_lt _ (List.getElem_mem (by omega))

theorem vzero_len (n : ℕ) : (vzero (List.range n)).length = n := by simp [vzero]

theorem vzero_lt {q : ℕ} (hq : 0 < q) (n : ℕ) : ∀ a ∈ vzero (List.range n), a < q := by
  intro a ha
  obtain ⟨_, _, rfl⟩ := List.mem_map.1 ha
  exact hq

theorem vzero_getD (n j : ℕ) : (vzero (List.range n)).getD j 0 = 0 := by
  by_cases hj : j < n
  · have hlt : j < (vzero (List.range n)).length := by simp [vzero, hj]
    rw [List.getD_eq_getElem _ _ hlt]
    simp [vzero]
  · rw [List.getD_eq_default _ _ (by simp [vzero]; omega)]

theorem length_vadd (q : ℕ) (x y : List ℕ) (h : x.length = y.length) :
    (vadd q x y).length = x.length := by simp [vadd, h]

theorem vadd_lt {q : ℕ} (hq : 0 < q) (x y : List ℕ) : ∀ a ∈ vadd q x y, a < q := by
  intro a ha
  obtain ⟨_, _, rfl⟩ := List.mem_map.1 ha
  simp [addq, hq.ne', Nat.mod_lt _ hq]

theorem getD_vadd {q : ℕ} (hq : q ≠ 0) (x y : List ℕ) (n : ℕ) (hx : x.length = n) (hy : y.length = n)
    (j : ℕ) (hj : j < n) :
    (((vadd q x y).getD j 0 : ℕ) : ZMod q) = ((x.getD j 0 : ℕ) : ZMod q) + ((y.getD j 0 : ℕ) : ZMod q) := by
  have hxy : j < (x.zip y).length := by rw [List.length_zip, lt_min_iff]; omega
  unfold vadd
  rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hxy), List.getElem_map, List.getElem_zip]
  rw [cast_addq hq, List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]

theorem foldl_vadd_spec {q n : ℕ} (hq : 0 < q) (ks : List ℕ) (vec : ℕ → List ℕ)
    (hvec : ∀ k ∈ ks, (vec k).length = n ∧ ∀ a ∈ vec k, a < q) (acc : List ℕ)
    (hacc_len : acc.length = n) (hacc_lt : ∀ a ∈ acc, a < q) :
    let res := ks.foldl (fun a k => vadd q a (vec k)) acc
    res.length = n ∧ (∀ a ∈ res, a < q) ∧
    (∀ j < n, ((res.getD j 0 : ℕ) : ZMod q) =
      ((acc.getD j 0 : ℕ) : ZMod q) + (ks.map (fun k => (((vec k).getD j 0 : ℕ) : ZMod q))).sum) := by
  induction ks generalizing acc with
  | nil =>
    refine ⟨hacc_len, hacc_lt, ?_⟩
    simp
  | cons k ks ih =>
    have hk := hvec k List.mem_cons_self
    have hstep_len : (vadd q acc (vec k)).length = n := by
      rw [length_vadd _ _ _ (by rw [hacc_len, hk.1]), hacc_len]
    have hstep_lt : ∀ a ∈ vadd q acc (vec k), a < q := vadd_lt hq _ _
    have hih := ih (fun k' hk' => hvec k' (List.mem_cons_of_mem _ hk'))
      (vadd q acc (vec k)) hstep_len hstep_lt
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    refine ⟨hih.1, hih.2.1, fun j hj => ?_⟩
    rw [hih.2.2 j hj, getD_vadd hq.ne' acc (vec k) n hacc_len hk.1 j hj]
    ring

def entryVec (q ℓ : ℕ) (b : Block) (a : Fin ℓ → Gq q) (j : ℕ) : ZMod q :=
  (((b.getD (idxOfA q ℓ a) ([], [])).1.getD j 0 : ℕ) : ZMod q)

def LevelInv {q : ℕ} [Fact q.Prime] (n m : ℕ) (h : Fin m → Fin n → ZMod q)
    (ℓ : ℕ) (blocks : List Block) : Prop :=
  blocks.length = B_fn q n ℓ ∧
  (∀ b ∈ blocks, b.length = A_fn q ℓ) ∧
  (blocks.flatMap (fun b => b.flatMap Prod.snd)).Nodup ∧
  (∀ i ∈ blocks.flatMap (fun b => b.flatMap Prod.snd), i < B_fn q n 0) ∧
  (∀ b ∈ blocks, ∀ e ∈ b,
    e.1.length = n ∧ (∀ a ∈ e.1, a < q) ∧
    (∀ j : Fin n, ((e.1.getD j.1 0 : ℕ) : ZMod q) =
      (e.2.map (fun i => if hi : i < m then h ⟨i, hi⟩ j else 0)).sum)) ∧
  (∀ b ∈ blocks, (b.getD 0 ([], [])).2 ≠ []) ∧
  (∀ b ∈ blocks, ∀ (j : Fin ℓ) (a : Fin ℓ → Gq q) (jn : Fin n),
    ∑ s : Gq q, s.1 * entryVec q ℓ b (Function.update a j s) jn.1 = 0)

theorem blocks0_inv {q n m : ℕ} [Fact q.Prime] (hq : 3 ≤ q) (hn : 1 ≤ n)
    (hm : q ^ (q ^ 2) * (n + 1) ^ (q - 1) ≤ m) (h : Fin m → Fin n → ZMod q) :
    let raw := F3SubsetSum.unaryD q ++ F3SubsetSum.Supplement.encodeSubsetSumInstance h
    let L := raw.length
    let allRange := List.range L
    let nums := parseNums raw
    let n' := nums.getD 1 0
    let m' := nums.getD 2 0
    let ent := nums.drop 3
    let mRange := allRange.take m'
    let H := mRange.map (fun i => (ent.drop (i * n')).take n')
    let m_q1 := ((allRange.take (nums.getD 0 0)).drop 1 |>.foldl (fun acc _ =>
      (mulCap (m' + 1) acc.1 (mulCap (m' + 1) acc.2 (n' + 1)),
       mulCap (m' + 1) acc.2 (nums.getD 0 0 - 1))) (1, 1)).1
    let blocks0 : List Block := (allRange.take m_q1).map (fun i => [(H.getD i [], [i])])
    LevelInv n m h 0 blocks0 := by
  intro raw L allRange nums n' m' ent mRange H m_q1 blocks0
  have hval := evalUniv_valid_true hq hn hm h
  rcases hval.1 with ⟨hq', hn', hm', hm_q1_raw, _⟩
  have hm_q1 : m_q1 = B_fn q n 0 := by
    dsimp only [m_q1, allRange, nums, n', m']
    exact hm_q1_raw
  have hB0_le : B_fn q n 0 ≤ m := B_fn_zero_le hq hm
  have hlen := length_inst_ge h
  have hmL : m ≤ L := by dsimp [L, raw]; omega
  have hB0L : m_q1 ≤ L := by rw [hm_q1]; exact hB0_le.trans hmL
  have hR_m_q1 : allRange.take m_q1 = List.range (B_fn q n 0) := by
    dsimp [allRange]; rw [hm_q1, List.take_range, min_eq_left (hB0_le.trans hmL)]
  have hH : H = (List.finRange m).map (fun i => (List.finRange n).map (fun j => (h i j).val)) := by
    dsimp only [H, mRange, allRange, ent, nums, n', m']
    rw [hn', hm']
    exact H_parse_eq h
  have hblocks0 : blocks0 = (List.range (B_fn q n 0)).map (fun i => [(H.getD i [], [i])]) := by
    simp only [blocks0, hR_m_q1]
  have hflat : blocks0.flatMap (fun b => b.flatMap Prod.snd) = List.range (B_fn q n 0) := by
    rw [hblocks0, List.flatMap_map]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    clear * -
    induction List.range (B_fn q n 0) with
    | nil => rfl
    | cons a l ih => simp [ih]
  refine ⟨by simp [hblocks0], ?_, by rw [hflat]; exact List.nodup_range, ?_, ?_, ?_, ?_⟩
  · intro b hb
    rw [hblocks0] at hb
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 hb
    simp [A_fn]
  · intro i hi
    rw [hflat, List.mem_range] at hi
    exact hi
  · intro b hb e he
    rw [hblocks0] at hb
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hb
    rw [List.mem_range] at hi
    simp only [List.mem_singleton] at he; subst he
    have hi_m : i < m := hi.trans_le hB0_le
    have hHi_lt : i < H.length := by rw [hH, List.length_map, List.length_finRange]; exact hi_m
    have hHi : H.getD i [] = (List.finRange n).map (fun j => (h ⟨i, hi_m⟩ j).val) := by
      rw [hH, List.getD_eq_getElem _ _ (by simp [hi_m]), List.getElem_map, List.getElem_finRange]
      rfl
    refine ⟨by rw [hHi]; simp, fun a ha => ?_, fun j => ?_⟩
    · rw [hHi] at ha
      obtain ⟨j, _, rfl⟩ := List.mem_map.1 ha
      exact ZMod.val_lt _
    · have hj_lt : j.1 < (H.getD i []).length := by rw [hHi, List.length_map, List.length_finRange]; exact j.2
      rw [hHi, List.getD_eq_getElem _ _ (by simp [j.2]), List.getElem_map, List.getElem_finRange]
      simp [hi_m]
  · intro b hb
    rw [hblocks0] at hb
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 hb
    simp
  · intro b _ j; exact j.elim0

theorem flatMap_eq_flatten_map {α β : Type*} (l : List α) (f : α → List β) :
    l.flatMap f = (l.map f).flatten := rfl

theorem nodup_le_bound {l : List ℕ} (hl : l.Nodup) (B : ℕ) (hb : ∀ x ∈ l, x < B) :
    l.length ≤ B := by
  have hcard : l.length ≤ (Finset.range B).card := by
    rw [← List.toFinset_card_of_nodup hl]
    exact Finset.card_le_card (fun x hx => Finset.mem_range.2 (hb x (List.mem_toFinset.1 hx)))
  simpa using hcard

theorem levelStep_preserves {q n m L ℓ : ℕ} [Fact q.Prime] (hq : 3 ≤ q) (hqL : q < L)
    (hn : 1 ≤ n) (hnL : n < L) (hm : q ^ (q ^ 2) * (n + 1) ^ (q - 1) ≤ m) (hmL : m < L)
    (h : Fin m → Fin n → ZMod q) (hℓ : ℓ < q - 1) (blocks : List Block)
    (hinv : LevelInv n m h ℓ blocks) (x_step : ℕ) :
    LevelInv n m h (ℓ + 1) (levelStep (List.range L) (List.range q) (List.range n) q n m blocks x_step) := by
  rcases hinv with ⟨hlen, hblen, hnodup, hbound, hentry, hnonempty, haxis⟩
  have hq0 : q ≠ 0 := by omega
  have hqpos : 0 < q := by omega
  have hB0_le : B_fn q n 0 ≤ m := B_fn_zero_le hq hm
  have hB_pos : 0 < B_fn q n ℓ := B_fn_pos hq n ℓ
  have hB_succ_pos : 0 < B_fn q n (ℓ + 1) := B_fn_pos hq n (ℓ + 1)
  have hA_pos : 0 < A_fn q ℓ := A_fn_pos hq ℓ
  have hB_le : B_fn q n ℓ ≤ B_fn q n 0 := B_fn_antitone hq n (Nat.zero_le ℓ)
  have hB_succ_le : B_fn q n (ℓ + 1) ≤ B_fn q n 0 := B_fn_antitone hq n (Nat.zero_le (ℓ + 1))
  have hAprev : (blocks.getD 0 []).length = A_fn q ℓ := by
    have h0 : 0 < blocks.length := by rw [hlen]; exact hB_pos
    exact hblen _ (by rw [List.getD_eq_getElem _ _ h0]; exact List.getElem_mem h0)
  set Aprev := (blocks.getD 0 []).length
  set E := Aprev * (n + 1)
  set d := Aprev * n
  have hE_pos : 0 < E := by dsimp [E]; rw [hAprev]; exact Nat.mul_pos hA_pos (by omega)
  have hd_pos : 0 < d := by dsimp [d]; rw [hAprev]; exact Nat.mul_pos hA_pos (by omega)
  have hd_lt_E : d < E := by dsimp [d, E]; rw [hAprev]; nlinarith
  have hstep_B : B_fn q n ℓ = B_fn q n (ℓ + 1) * E := by
    dsimp [E]; rw [hAprev]; exact B_fn_step n ℓ hℓ
  have hnumChunks : (if E == 0 then 0 else blocks.length / E) = B_fn q n (ℓ + 1) := by
    simp only [hE_pos.ne', beq_iff_eq, ↓reduceIte, hlen, hstep_B, Nat.mul_div_cancel _ hE_pos]
  have hEL : E ≤ L := by
    have : E ≤ B_fn q n ℓ := by
      rw [hstep_B]
      exact Nat.le_mul_of_pos_left E hB_succ_pos
    exact this.trans (hB_le.trans (hB0_le.trans hmL.le))
  have hqRange : (List.range L).take q = List.range q := by rw [List.take_range, min_eq_left hqL.le]
  have hnRange : (List.range L).take n = List.range n := by rw [List.take_range, min_eq_left hnL.le]
  have hERange : (List.range L).take E = List.range E := by rw [List.take_range, min_eq_left hEL]
  have hAprevL : Aprev ≤ L := by dsimp [E] at hEL; nlinarith
  have hAprevRange : (List.range L).take Aprev = List.range Aprev := by
    rw [List.take_range, min_eq_left hAprevL]
  have hncL : B_fn q n (ℓ + 1) ≤ L := hB_succ_le.trans (hB0_le.trans hmL.le)
  have hncRange : (List.range L).take (B_fn q n (ℓ + 1)) = List.range (B_fn q n (ℓ + 1)) := by
    rw [List.take_range, min_eq_left hncL]
  have hchunk_spec : ∀ c < B_fn q n (ℓ + 1),
      let chunk := (blocks.drop (c * E)).take E
      let W_list := chunk.map (fun b => b.flatMap Prod.fst)
      let dep := findDep (List.range L) (List.range q) q W_list
      chunk.length = E ∧
      (∀ k < E, chunk.getD k [] = blocks.getD (c * E + k) []) ∧
      W_list.length = E ∧
      (∀ k < E, (W_list.getD k []).length = d ∧ ∀ a ∈ W_list.getD k [], a < q) ∧
      dep.length = E ∧ (∀ a ∈ dep, a < q) ∧
      (∀ (idx' : ℕ) (j : ℕ), idx' < Aprev → j < n →
        ∑ k ∈ Finset.range E, ((dep.getD k 0 : ℕ) : ZMod q) *
          ((((chunk.getD k []).getD idx' ([], [])).1.getD j 0 : ℕ) : ZMod q) = 0) ∧
      (∃ k₀ < E, dep.getD k₀ 0 = 1) := by
    intro c hc
    set chunk := (blocks.drop (c * E)).take E
    set W_list := chunk.map (fun b => b.flatMap Prod.fst)
    set dep := findDep (List.range L) (List.range q) q W_list
    have hcE : c * E + E ≤ blocks.length := by
      rw [hlen, hstep_B]
      calc c * E + E = (c + 1) * E := by ring
        _ ≤ B_fn q n (ℓ + 1) * E := Nat.mul_le_mul_right E hc
    have hclen : chunk.length = E := by
      dsimp [chunk]; rw [List.length_take, List.length_drop]; omega
    have hck : ∀ k < E, chunk.getD k [] = blocks.getD (c * E + k) [] := fun k hk =>
      getD_drop_take blocks c E k [] hk hcE
    have hWlen : W_list.length = E := by simp [W_list, hclen]
    have hW_mem : ∀ k < E, chunk.getD k [] ∈ blocks := by
      intro k hk
      rw [hck k hk]
      have hlt : c * E + k < blocks.length := by omega
      rw [List.getD_eq_getElem _ _ hlt]
      exact List.getElem_mem hlt
    have hW_spec : ∀ k < E, (W_list.getD k []).length = d ∧ ∀ a ∈ W_list.getD k [], a < q := by
      intro k hk
      have hWk : W_list.getD k [] = (chunk.getD k []).flatMap Prod.fst := by
        dsimp [W_list]
        rw [List.getD_eq_getElem _ _ (by simp [hclen, hk]), List.getElem_map,
          List.getD_eq_getElem _ _ (by simp [hclen, hk])]
      rw [hWk]
      have hbk := hW_mem k hk
      have hbk_len : (chunk.getD k []).length = Aprev := by rw [hAprev]; exact hblen _ hbk
      refine ⟨?_, fun a ha => ?_⟩
      · rw [flatMap_eq_flatten_map, List.length_flatten]
        have hmap : ((chunk.getD k []).map Prod.fst).map List.length =
            List.replicate Aprev n := by
          apply List.eq_replicate_iff.2
          refine ⟨by rw [List.length_map, List.length_map, hbk_len], fun m' hm' => ?_⟩
          obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hm'
          obtain ⟨e, he, rfl⟩ := List.mem_map.1 hl'
          exact (hentry _ hbk e he).1
        rw [hmap, List.sum_replicate, smul_eq_mul]
      · obtain ⟨e, he, hae⟩ := List.mem_flatMap.1 ha
        exact (hentry _ hbk e he).2.1 a hae
    have hfd := findDep_spec hq hqL.le hEL hd_pos hd_lt_E W_list hWlen hW_spec
    refine ⟨hclen, hck, hWlen, hW_spec, hfd.1, hfd.2.1, ?_, hfd.2.2.2⟩
    intro idx' j hidx' hj
    have hidx_lt : idx' * n + j < d := by dsimp [d]; nlinarith
    have hsum := hfd.2.2.1 (idx' * n + j) hidx_lt
    refine (Finset.sum_congr rfl fun k hk => ?_).trans hsum
    rw [Finset.mem_range] at hk
    have hk_chunk : k < chunk.length := by rw [hclen]; exact hk
    have hk_W : k < W_list.length := by rw [hWlen]; exact hk
    have hWk : W_list.getD k [] = (chunk.getD k []).flatMap Prod.fst := by
      dsimp [W_list]
      rw [List.getD_eq_getElem _ _ hk_W, List.getElem_map, List.getD_eq_getElem _ _ hk_chunk]
    have hbk := hW_mem k hk
    have hbk_len : (chunk.getD k []).length = Aprev := by rw [hAprev]; exact hblen _ hbk
    have hidx'_bk : idx' < (chunk.getD k []).length := by rw [hbk_len]; exact hidx'
    have hidx'_map : idx' < ((chunk.getD k []).map Prod.fst).length := by rw [List.length_map]; exact hidx'_bk
    have hflat_get := getD_flatten_eq ((chunk.getD k []).map Prod.fst) n
      (fun l hl => by obtain ⟨e, he, rfl⟩ := List.mem_map.1 hl; exact (hentry _ hbk e he).1)
      0 idx' j hidx'_map hj
    have hget_map : ((chunk.getD k []).map Prod.fst).getD idx' [] =
        ((chunk.getD k []).getD idx' ([], [])).1 := by
      rw [List.getD_eq_getElem _ _ hidx'_map, List.getElem_map,
        List.getD_eq_getElem _ _ hidx'_bk]
    dsimp only [toV]
    rw [hWk, flatMap_eq_flatten_map, hflat_get, hget_map]
  set rawNext := (List.range (B_fn q n (ℓ + 1))).map
    (buildChunk (List.range L) (List.range q) (List.range n) q n blocks Aprev E)
  have hrawNext_len : rawNext.length = B_fn q n (ℓ + 1) := by simp [rawNext]
  have hbuild_spec : ∀ c < B_fn q n (ℓ + 1),
      let b := buildChunk (List.range L) (List.range q) (List.range n) q n blocks Aprev E c
      b.length = A_fn q (ℓ + 1) ∧
      (∀ e ∈ b, e.1.length = n ∧ (∀ a ∈ e.1, a < q) ∧
        (∀ j : Fin n, ((e.1.getD j.1 0 : ℕ) : ZMod q) =
          (e.2.map (fun i => if hi : i < m then h ⟨i, hi⟩ j else 0)).sum)) ∧
      (b.getD 0 ([], [])).2 ≠ [] ∧
      (∀ (j : Fin (ℓ + 1)) (a : Fin (ℓ + 1) → Gq q) (jn : Fin n),
        ∑ s : Gq q, s.1 * entryVec q (ℓ + 1) b (Function.update a j s) jn.1 = 0) := by
    intro c hc
    have hcs := hchunk_spec c hc
    rcases hcs with ⟨hclen, hck, _, _, hdeplen, hdeplt, hdep_sum, k₀, hk0_lt, hk0_eq⟩
    set chunk := (blocks.drop (c * E)).take E
    set W_list := chunk.map (fun b => b.flatMap Prod.fst)
    set dep := findDep (List.range L) (List.range q) q W_list
    have hdropq : (List.range q).drop 1 = (List.range (q - 1)).map (· + 1) := by
      cases q with
      | zero => omega
      | succ q' =>
        rw [List.range_succ_eq_map]
        simp
    have hdropq_len : ((List.range q).drop 1).length = q - 1 := by simp
    have hb_eq : buildChunk (List.range L) (List.range q) (List.range n) q n blocks Aprev E c =
        ((List.range q).drop 1).flatMap (fun s =>
          (List.range Aprev).map (fun idx' =>
            let ks := (List.range E).filter (fun k => dep.getD k 0 == s)
            (ks.foldl (fun acc k => vadd q acc ((chunk.getD k []).getD idx' ([], [])).1) (vzero (List.range n)),
             ks.flatMap (fun k => ((chunk.getD k []).getD idx' ([], [])).2)))) := by
      unfold buildChunk
      rw [hERange, hAprevRange]
    have hks_entry : ∀ (s : ℕ) (idx' : ℕ) (hidx' : idx' < Aprev),
        let ks := (List.range E).filter (fun k => dep.getD k 0 == s)
        let w' := ks.foldl (fun acc k => vadd q acc ((chunk.getD k []).getD idx' ([], [])).1) (vzero (List.range n))
        let supp' := ks.flatMap (fun k => ((chunk.getD k []).getD idx' ([], [])).2)
        w'.length = n ∧ (∀ a ∈ w', a < q) ∧
        (∀ j : Fin n, ((w'.getD j.1 0 : ℕ) : ZMod q) =
          (ks.map (fun k => (((((chunk.getD k []).getD idx' ([], [])).1.getD j.1 0 : ℕ) : ZMod q)))).sum) ∧
        (∀ j : Fin n, ((w'.getD j.1 0 : ℕ) : ZMod q) =
          (supp'.map (fun i => if hi : i < m then h ⟨i, hi⟩ j else 0)).sum) := by
      intro s idx' hidx' ks w' supp'
      have hvec : ∀ k ∈ ks,
          (((chunk.getD k []).getD idx' ([], [])).1.length = n ∧
           ∀ a ∈ ((chunk.getD k []).getD idx' ([], [])).1, a < q) ∧
          (∀ j : Fin n, ((((chunk.getD k []).getD idx' ([], [])).1.getD j.1 0 : ℕ) : ZMod q) =
            ((((chunk.getD k []).getD idx' ([], [])).2).map
              (fun i => if hi : i < m then h ⟨i, hi⟩ j else 0)).sum) := by
        intro k hk
        rw [List.mem_filter, List.mem_range] at hk
        have hbk : chunk.getD k [] ∈ blocks := by
          rw [hck k hk.1]
          have hlt : c * E + k < blocks.length := by
            rw [hlen, hstep_B]
            calc c * E + k < c * E + E := by omega
              _ = (c + 1) * E := by ring
              _ ≤ B_fn q n (ℓ + 1) * E := Nat.mul_le_mul_right E hc
          rw [List.getD_eq_getElem _ _ hlt]
          exact List.getElem_mem hlt
        have hbk_len : (chunk.getD k []).length = Aprev := by rw [hAprev]; exact hblen _ hbk
        have hidx'_bk : idx' < (chunk.getD k []).length := by rw [hbk_len]; exact hidx'
        have hek : (chunk.getD k []).getD idx' ([], []) ∈ chunk.getD k [] := by
          rw [List.getD_eq_getElem _ _ hidx'_bk]
          exact List.getElem_mem hidx'_bk
        have he_spec := hentry _ hbk _ hek
        exact ⟨⟨he_spec.1, he_spec.2.1⟩, he_spec.2.2⟩
      have hfold := foldl_vadd_spec hqpos ks (fun k => ((chunk.getD k []).getD idx' ([], [])).1)
        (fun k hk => (hvec k hk).1) (vzero (List.range n)) (vzero_len n) (vzero_lt hqpos n)
      refine ⟨hfold.1, hfold.2.1, fun j => ?_, fun j => ?_⟩
      · have hfz := hfold.2.2 j.1 j.2
        rw [vzero_getD, Nat.cast_zero, zero_add] at hfz
        exact hfz
      · have hfz := hfold.2.2 j.1 j.2
        rw [vzero_getD, Nat.cast_zero, zero_add] at hfz
        rw [hfz]
        dsimp only [supp']
        rw [flatMap_eq_flatten_map, List.map_flatten, List.sum_flatten, List.map_map, List.map_map]
        congr 1
        exact List.map_congr_left fun k hk => (hvec k hk).2 j
    have hblen_next : (buildChunk (List.range L) (List.range q) (List.range n) q n blocks Aprev E c).length =
        A_fn q (ℓ + 1) := by
      rw [hb_eq, flatMap_eq_flatten_map, List.length_flatten]
      have hmap : ∀ {α : Type} (f : ℕ → List α), (∀ s, (f s).length = Aprev) →
          (((List.range q).drop 1).map f).map List.length = List.replicate (q - 1) Aprev := by
        intro α f hf
        apply List.eq_replicate_iff.2
        exact ⟨by simp, fun r hr => by
          obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hr
          obtain ⟨s, _, rfl⟩ := List.mem_map.1 hl'
          exact hf s⟩
      rw [hmap _ (fun s => by simp), List.sum_replicate, smul_eq_mul]
      simp only [hAprev, A_fn, pow_succ']
    have hentry_next : ∀ e ∈ buildChunk (List.range L) (List.range q) (List.range n) q n blocks Aprev E c,
        e.1.length = n ∧ (∀ a ∈ e.1, a < q) ∧
        (∀ j : Fin n, ((e.1.getD j.1 0 : ℕ) : ZMod q) =
          (e.2.map (fun i => if hi : i < m then h ⟨i, hi⟩ j else 0)).sum) := by
      intro e he
      rw [hb_eq] at he
      obtain ⟨s, _, he'⟩ := List.mem_flatMap.1 he
      obtain ⟨idx', hidx', rfl⟩ := List.mem_map.1 he'
      rw [List.mem_range] at hidx'
      have hs := hks_entry s idx' hidx'
      exact ⟨hs.1, hs.2.1, hs.2.2.2⟩
    have hget_pair : ∀ (s : Gq q) (idx' : ℕ), idx' < Aprev →
        ((buildChunk (List.range L) (List.range q) (List.range n) q n blocks Aprev E c).getD
          ((s.1.val - 1) * Aprev + idx') ([], [])) =
          let ks := (List.range E).filter (fun k => dep.getD k 0 == s.1.val)
          (ks.foldl (fun acc k => vadd q acc ((chunk.getD k []).getD idx' ([], [])).1) (vzero (List.range n)),
           ks.flatMap (fun k => ((chunk.getD k []).getD idx' ([], [])).2)) := by
      intro s idx' hidx'
      have hs_lt := (val_pred_lt (by omega) s).2
      have hs_ge := (val_pred_lt (by omega) s).1
      rw [hb_eq, flatMap_eq_flatten_map]
      have hflat_g := getD_flatten_eq
        (((List.range q).drop 1).map (fun sv => (List.range Aprev).map (fun i =>
          let ks := (List.range E).filter (fun k => dep.getD k 0 == sv)
          (ks.foldl (fun acc k => vadd q acc ((chunk.getD k []).getD i ([], [])).1) (vzero (List.range n)),
           ks.flatMap (fun k => ((chunk.getD k []).getD i ([], [])).2)))))
        Aprev (fun l hl => by obtain ⟨sv, _, rfl⟩ := List.mem_map.1 hl; simp)
        ([], []) (s.1.val - 1) idx' (by simp [hs_lt]) hidx'
      rw [hflat_g]
      have houter_lt : s.1.val - 1 < (((List.range q).drop 1).map (fun sv => (List.range Aprev).map (fun i =>
          let ks := (List.range E).filter (fun k => dep.getD k 0 == sv)
          (ks.foldl (fun acc k => vadd q acc ((chunk.getD k []).getD i ([], [])).1) (vzero (List.range n)),
           ks.flatMap (fun k => ((chunk.getD k []).getD i ([], [])).2))))).length := by
        simp [hs_lt]
      have houter : (((List.range q).drop 1).map (fun sv => (List.range Aprev).map (fun i =>
          let ks := (List.range E).filter (fun k => dep.getD k 0 == sv)
          (ks.foldl (fun acc k => vadd q acc ((chunk.getD k []).getD i ([], [])).1) (vzero (List.range n)),
           ks.flatMap (fun k => ((chunk.getD k []).getD i ([], [])).2))))).getD (s.1.val - 1) [] =
          (List.range Aprev).map (fun i =>
            let ks := (List.range E).filter (fun k => dep.getD k 0 == s.1.val)
            (ks.foldl (fun acc k => vadd q acc ((chunk.getD k []).getD i ([], [])).1) (vzero (List.range n)),
             ks.flatMap (fun k => ((chunk.getD k []).getD i ([], [])).2))) := by
        rw [List.getD_eq_getElem _ _ houter_lt]
        simp only [List.getElem_map, List.getElem_drop, List.getElem_range,
          show 1 + (s.1.val - 1) = s.1.val by omega]
      have hinner_lt : idx' < ((List.range Aprev).map (fun i =>
          let ks := (List.range E).filter (fun k => dep.getD k 0 == s.1.val)
          (ks.foldl (fun acc k => vadd q acc ((chunk.getD k []).getD i ([], [])).1) (vzero (List.range n)),
           ks.flatMap (fun k => ((chunk.getD k []).getD i ([], [])).2)))).length := by
        simp [hidx']
      rw [houter, List.getD_eq_getElem _ _ hinner_lt]
      simp only [List.getElem_map, List.getElem_range]
    have hnonempty_next :
        ((buildChunk (List.range L) (List.range q) (List.range n) q n blocks Aprev E c).getD 0 ([], [])).2 ≠ [] := by
      have hv1 : (1 : ZMod q).val = 1 := by
        rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)]
      have h0eq := hget_pair ⟨1, one_ne_zero⟩ 0 (by rw [hAprev]; exact hA_pos)
      have hidx0 : ((⟨1, one_ne_zero⟩ : Gq q).1.val - 1) * Aprev + 0 = 0 := by
        simp [hv1]
      rw [hidx0] at h0eq
      rw [h0eq]
      have hk0_mem : k₀ ∈ (List.range E).filter (fun k => dep.getD k 0 == (⟨1, one_ne_zero⟩ : Gq q).1.val) := by
        rw [List.mem_filter, List.mem_range, beq_iff_eq]
        exact ⟨hk0_lt, by rw [hv1, hk0_eq]⟩
      have hbk0 : chunk.getD k₀ [] ∈ blocks := by
        rw [hck k₀ hk0_lt]
        have hlt : c * E + k₀ < blocks.length := by
          rw [hlen, hstep_B]
          calc c * E + k₀ < c * E + E := by omega
            _ = (c + 1) * E := by ring
            _ ≤ B_fn q n (ℓ + 1) * E := Nat.mul_le_mul_right E hc
        rw [List.getD_eq_getElem _ _ hlt]
        exact List.getElem_mem hlt
      have hne0 := hnonempty _ hbk0
      intro hemp
      have hsub_emp : ((chunk.getD k₀ []).getD 0 ([], [])).2 = [] := by
        have hmem_nil : ∀ i ∈ ((chunk.getD k₀ []).getD 0 ([], [])).2,
            i ∈ ((List.range E).filter (fun k => dep.getD k 0 == (⟨1, one_ne_zero⟩ : Gq q).1.val)).flatMap
              (fun k => ((chunk.getD k []).getD 0 ([], [])).2) :=
          fun i hi => List.mem_flatMap.2 ⟨k₀, hk0_mem, hi⟩
        dsimp only at hemp
        rw [hemp] at hmem_nil
        exact List.eq_nil_iff_forall_not_mem.2 fun i hi => by simpa using hmem_nil i hi
      exact hne0 hsub_emp
    have haxis_next : ∀ (j : Fin (ℓ + 1)) (a : Fin (ℓ + 1) → Gq q) (jn : Fin n),
        ∑ s : Gq q, s.1 * entryVec q (ℓ + 1)
          (buildChunk (List.range L) (List.range q) (List.range n) q n blocks Aprev E c)
          (Function.update a j s) jn.1 = 0 := by
      intro j a jn
      cases j using Fin.cases with
      | zero =>
        let a' : Fin ℓ → Gq q := Fin.tail a
        have ha'_lt : idxOfA q ℓ a' < Aprev := by rw [hAprev]; exact idxOfA_lt hq ℓ a'
        have hentry_s : ∀ s : Gq q,
            entryVec q (ℓ + 1)
              (buildChunk (List.range L) (List.range q) (List.range n) q n blocks Aprev E c)
              (Function.update a 0 s) jn.1 =
            (((List.range E).filter (fun k => dep.getD k 0 == s.1.val)).map
              (fun k => ((((chunk.getD k []).getD (idxOfA q ℓ a') ([], [])).1.getD jn.1 0 : ℕ) : ZMod q))).sum := by
          intro s
          have hupd : Function.update a 0 s = Fin.cons s a' := by
            funext i
            cases i using Fin.cases with
            | zero => simp
            | succ i => simp [a', Fin.tail]
          unfold entryVec
          rw [hupd, idxOfA_cons, ← hAprev, hget_pair s (idxOfA q ℓ a') ha'_lt]
          exact (hks_entry s.1.val (idxOfA q ℓ a') ha'_lt).2.2.1 jn
        simp_rw [hentry_s]
        let eIco : Finset.Ico 1 q ≃ Gq q :=
          { toFun := fun x => ⟨(x.1 : ZMod q), by
              have hx := Finset.mem_Ico.1 x.2
              rw [Ne, ZMod.natCast_eq_zero_iff]
              intro hdvd
              have := Nat.le_of_dvd (by omega) hdvd
              omega⟩
            invFun := fun s => ⟨s.1.val, Finset.mem_Ico.2
              ⟨(val_pred_lt (by omega) s).1, ZMod.val_lt _⟩⟩
            left_inv := fun x => by
              ext; simp [ZMod.val_natCast_of_lt (Finset.mem_Ico.1 x.2).2]
            right_inv := fun s => by ext; simp }
        rw [← Equiv.sum_comp eIco]
        have heq_Ico : ∑ x : Finset.Ico 1 q, (eIco x).1 *
            (((List.range E).filter (fun k => dep.getD k 0 == (eIco x).1.val)).map
              (fun k => ((((chunk.getD k []).getD (idxOfA q ℓ a') ([], [])).1.getD jn.1 0 : ℕ) : ZMod q))).sum =
            ∑ sv ∈ Finset.Ico 1 q, (sv : ZMod q) *
              (((List.range E).filter (fun k => dep.getD k 0 == sv)).map
                (fun k => ((((chunk.getD k []).getD (idxOfA q ℓ a') ([], [])).1.getD jn.1 0 : ℕ) : ZMod q))).sum := by
          rw [← Finset.sum_attach (Finset.Ico 1 q)]
          refine Finset.sum_congr rfl fun x _ => ?_
          have hxv : (eIco x).1.val = x.1 := ZMod.val_natCast_of_lt (Finset.mem_Ico.1 x.2).2
          rw [hxv]
          rfl
        rw [heq_Ico, sum_Ico_dep (by omega) dep hdeplen hdeplt]
        exact hdep_sum (idxOfA q ℓ a') jn.1 ha'_lt jn.2
      | succ j' =>
        let s₀ : Gq q := a 0
        let a' : Fin ℓ → Gq q := Fin.tail a
        have ha'_lt : ∀ s : Gq q, idxOfA q ℓ (Function.update a' j' s) < Aprev := fun s => by
          rw [hAprev]; exact idxOfA_lt hq ℓ _
        have hentry_s : ∀ s : Gq q,
            entryVec q (ℓ + 1)
              (buildChunk (List.range L) (List.range q) (List.range n) q n blocks Aprev E c)
              (Function.update a j'.succ s) jn.1 =
            (((List.range E).filter (fun k => dep.getD k 0 == s₀.1.val)).map
              (fun k => entryVec q ℓ (chunk.getD k []) (Function.update a' j' s) jn.1)).sum := by
          intro s
          have hupd : Function.update a j'.succ s = Fin.cons s₀ (Function.update a' j' s) := by
            funext i
            cases i using Fin.cases with
            | zero => simp [s₀, (Fin.succ_ne_zero j').symm]
            | succ i => simp [a', Fin.tail, Function.update_apply]
          unfold entryVec
          rw [hupd, idxOfA_cons, ← hAprev, hget_pair s₀ (idxOfA q ℓ (Function.update a' j' s)) (ha'_lt s)]
          exact (hks_entry s₀.1.val (idxOfA q ℓ (Function.update a' j' s)) (ha'_lt s)).2.2.1 jn
        simp_rw [hentry_s]
        set ks := (List.range E).filter (fun k => dep.getD k 0 == s₀.1.val)
        have hks_nd : ks.Nodup := List.nodup_range.filter _
        have hswap : ∑ s : Gq q, (ks.map (fun k => s.1 * entryVec q ℓ (chunk.getD k []) (Function.update a' j' s) jn.1)).sum =
            ∑ k ∈ ks.toFinset, ∑ s : Gq q, s.1 * entryVec q ℓ (chunk.getD k []) (Function.update a' j' s) jn.1 := by
          have h1 : ∀ s : Gq q, (ks.map (fun k => s.1 * entryVec q ℓ (chunk.getD k []) (Function.update a' j' s) jn.1)).sum =
              ∑ k ∈ ks.toFinset, s.1 * entryVec q ℓ (chunk.getD k []) (Function.update a' j' s) jn.1 :=
            fun s => list_map_sum_eq_finset ks hks_nd _
          simp_rw [h1]
          exact Finset.sum_comm
        have heq_map : ∀ s : Gq q,
            s.1 * (ks.map (fun k => entryVec q ℓ (chunk.getD k []) (Function.update a' j' s) jn.1)).sum =
            (ks.map (fun k => s.1 * entryVec q ℓ (chunk.getD k []) (Function.update a' j' s) jn.1)).sum := by
          intro s
          rw [list_map_sum_eq_finset ks hks_nd, list_map_sum_eq_finset ks hks_nd, Finset.mul_sum]
        simp_rw [heq_map]
        rw [hswap]
        apply Finset.sum_eq_zero
        intro k hk
        rw [List.mem_toFinset] at hk
        simp only [ks, List.mem_filter, List.mem_range] at hk
        have hbk : chunk.getD k [] ∈ blocks := by
          rw [hck k hk.1]
          have hlt : c * E + k < blocks.length := by
            rw [hlen, hstep_B]
            calc c * E + k < c * E + E := by omega
              _ = (c + 1) * E := by ring
              _ ≤ B_fn q n (ℓ + 1) * E := Nat.mul_le_mul_right E hc
          rw [List.getD_eq_getElem _ _ hlt]
          exact List.getElem_mem hlt
        exact haxis _ hbk j' a' jn
    exact ⟨hblen_next, hentry_next, hnonempty_next, haxis_next⟩
  -- Prove Nodup & bound of flattened supports for rawNext
  let L_supp : List (List ℕ) := blocks.flatMap (fun b => b.map Prod.snd)
  have hL_supp_flat : L_supp.flatten = blocks.flatMap (fun b => b.flatMap Prod.snd) := by
    dsimp [L_supp]
    clear * -
    induction blocks with
    | nil => rfl
    | cons b bs ih =>
      rw [List.flatMap_cons, List.flatten_append, ih, List.flatMap_cons, ← flatMap_eq_flatten_map]
  have hL_supp_len : L_supp.length = blocks.length * Aprev := by
    dsimp [L_supp]
    rw [flatMap_eq_flatten_map, List.length_flatten]
    have hmap : (blocks.map (fun b => b.map Prod.snd)).map List.length =
        List.replicate blocks.length Aprev := by
      apply List.eq_replicate_iff.2
      refine ⟨by simp, fun r hr => ?_⟩
      obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hr
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hl'
      rw [List.length_map, hAprev, hblen b hb]
    rw [hmap, List.sum_replicate, smul_eq_mul]
  have hL_supp_get : ∀ p < blocks.length, ∀ idx' < Aprev,
      L_supp.getD (p * Aprev + idx') [] = ((blocks.getD p []).getD idx' ([], [])).2 := by
    intro p hp idx' hidx'
    dsimp [L_supp]
    rw [flatMap_eq_flatten_map, getD_flatten_eq (blocks.map (fun b => b.map Prod.snd)) Aprev
      (fun l hl => by obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hl; rw [List.length_map, hAprev, hblen b hb])
      [] p idx' (by simpa using hp) hidx']
    have hb1 : (blocks.map (fun b => b.map Prod.snd)).getD p [] = blocks[p].map Prod.snd := by
      rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hp), List.getElem_map]
    have hbp_len : blocks[p].length = Aprev := by rw [hAprev]; exact hblen _ (List.getElem_mem hp)
    have hidx_bp : idx' < blocks[p].length := by rw [hbp_len]; exact hidx'
    have hb2 : (blocks[p].map Prod.snd).getD idx' [] = (blocks[p][idx']).2 := by
      rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hidx_bp), List.getElem_map]
    have hb3 : blocks.getD p [] = blocks[p] := List.getD_eq_getElem _ _ hp
    have hb4 : blocks[p].getD idx' ([], []) = blocks[p][idx'] :=
      List.getD_eq_getElem _ _ hidx_bp
    rw [hb1, hb2, hb3, hb4]
  let deps : ℕ → List ℕ := fun c =>
    findDep (List.range L) (List.range q) q
      (((blocks.drop (c * E)).take E).map (fun b => b.flatMap Prod.fst))
  let idxs : List ℕ :=
    (List.range (B_fn q n (ℓ + 1))).flatMap (fun c =>
      ((List.range q).drop 1).flatMap (fun s =>
        (List.range Aprev).flatMap (fun idx' =>
          ((List.range E).filter (fun k => (deps c).getD k 0 == s)).map
            (fun k => (c * E + k) * Aprev + idx'))))
  have hrawNext_supp :
      rawNext.flatMap (fun b => b.flatMap Prod.snd) = idxs.flatMap (fun x => L_supp.getD x []) := by
    have hff : ∀ {α β γ : Type} (l : List α) (f : α → List β) (g : β → List γ),
        (l.flatMap f).flatMap g = l.flatMap (fun x => (f x).flatMap g) := by
      intro α β γ l f g
      induction l with
      | nil => rfl
      | cons a l ih => simp [List.flatMap_cons, List.flatMap_append, ih]
    dsimp only [rawNext, idxs, deps]
    rw [List.flatMap_map, hff, flatMap_eq_flatten_map, flatMap_eq_flatten_map]
    congr 1
    apply List.map_congr_left
    intro c hc
    rw [List.mem_range] at hc
    have hcs := hchunk_spec c hc
    unfold buildChunk
    rw [hERange, hAprevRange]
    conv_lhs => rw [hff]
    conv_rhs => rw [hff]
    rw [flatMap_eq_flatten_map, flatMap_eq_flatten_map]
    congr 1
    apply List.map_congr_left
    intro s _
    rw [List.flatMap_map, hff, flatMap_eq_flatten_map, flatMap_eq_flatten_map]
    congr 1
    apply List.map_congr_left
    intro idx' hidx'
    rw [List.mem_range] at hidx'
    dsimp only
    rw [List.flatMap_map, flatMap_eq_flatten_map, flatMap_eq_flatten_map]
    congr 1
    apply List.map_congr_left
    intro k hk
    rw [List.mem_filter, List.mem_range] at hk
    have hck := hcs.2.1 k hk.1
    rw [hck]
    have hp_lt : c * E + k < blocks.length := by
      rw [hlen, hstep_B]
      calc c * E + k < c * E + E := by omega
        _ = (c + 1) * E := by ring
        _ ≤ B_fn q n (ℓ + 1) * E := Nat.mul_le_mul_right E hc
    exact (hL_supp_get (c * E + k) hp_lt idx' hidx').symm
  have hidxs_nodup : idxs.Nodup := by
    apply nodup_flatMap_inj List.nodup_range
    · intro c _
      apply nodup_flatMap_inj ((List.nodup_range : (List.range q).Nodup).sublist (List.drop_sublist 1 _))
      · intro s _
        apply nodup_flatMap_inj List.nodup_range
        · intro idx' _
          apply List.Nodup.map
          · intro k₁ k₂ heq
            have hA : 0 < Aprev := by rw [hAprev]; exact hA_pos
            have h1 : (c * E + k₁) * Aprev = (c * E + k₂) * Aprev := Nat.add_right_cancel heq
            have h2 := Nat.eq_of_mul_eq_mul_right hA h1
            exact Nat.add_left_cancel h2
          · exact List.nodup_range.filter _
        · intro idx'₁ h₁ idx'₂ h₂ x hx₁ hx₂
          rw [List.mem_range] at h₁ h₂
          obtain ⟨k₁, _, rfl⟩ := List.mem_map.1 hx₁
          obtain ⟨k₂, _, hx₂⟩ := List.mem_map.1 hx₂
          have hmod := congrArg (· % Aprev) hx₂
          rw [mul_comm (c * E + k₂) Aprev, mul_comm (c * E + k₁) Aprev,
            Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt h₂, Nat.mod_eq_of_lt h₁] at hmod
          exact hmod.symm
      · intro s₁ _ s₂ _ x hx₁ hx₂
        obtain ⟨idx'₁, hidx'₁, hx₁⟩ := List.mem_flatMap.1 hx₁
        obtain ⟨idx'₂, hidx'₂, hx₂⟩ := List.mem_flatMap.1 hx₂
        rw [List.mem_range] at hidx'₁ hidx'₂
        obtain ⟨k₁, hk₁, rfl⟩ := List.mem_map.1 hx₁
        obtain ⟨k₂, hk₂, hx₂⟩ := List.mem_map.1 hx₂
        rw [List.mem_filter, List.mem_range, beq_iff_eq] at hk₁ hk₂
        have hA : 0 < Aprev := by rw [hAprev]; exact hA_pos
        have hdiv := congrArg (· / Aprev) hx₂
        rw [mul_comm (c * E + k₂) Aprev, mul_comm (c * E + k₁) Aprev,
          Nat.mul_add_div hA, Nat.mul_add_div hA, Nat.div_eq_of_lt hidx'₂,
          Nat.div_eq_of_lt hidx'₁, add_zero, add_zero] at hdiv
        have hk_eq : k₁ = k₂ := (Nat.add_left_cancel hdiv).symm
        rw [← hk₁.2, hk_eq, hk₂.2]
    · intro c₁ _ c₂ _ x hx₁ hx₂
      obtain ⟨s₁, _, hx₁⟩ := List.mem_flatMap.1 hx₁
      obtain ⟨s₂, _, hx₂⟩ := List.mem_flatMap.1 hx₂
      obtain ⟨idx'₁, hidx'₁, hx₁⟩ := List.mem_flatMap.1 hx₁
      obtain ⟨idx'₂, hidx'₂, hx₂⟩ := List.mem_flatMap.1 hx₂
      rw [List.mem_range] at hidx'₁ hidx'₂
      obtain ⟨k₁, hk₁, rfl⟩ := List.mem_map.1 hx₁
      obtain ⟨k₂, hk₂, hx₂⟩ := List.mem_map.1 hx₂
      rw [List.mem_filter, List.mem_range] at hk₁ hk₂
      have hA : 0 < Aprev := by rw [hAprev]; exact hA_pos
      have hdiv1 := congrArg (· / Aprev) hx₂
      rw [mul_comm (c₂ * E + k₂) Aprev, mul_comm (c₁ * E + k₁) Aprev,
        Nat.mul_add_div hA, Nat.mul_add_div hA, Nat.div_eq_of_lt hidx'₂,
        Nat.div_eq_of_lt hidx'₁, add_zero, add_zero] at hdiv1
      have hdiv2 := congrArg (· / E) hdiv1
      rw [mul_comm c₂ E, mul_comm c₁ E, Nat.mul_add_div hE_pos, Nat.mul_add_div hE_pos,
        Nat.div_eq_of_lt hk₂.1, Nat.div_eq_of_lt hk₁.1, add_zero, add_zero] at hdiv2
      exact hdiv2.symm
  have hidxs_bound : ∀ x ∈ idxs, x < L_supp.length := by
    intro x hx
    obtain ⟨c, hc, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨s, _, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨idx', hidx', hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
    rw [List.mem_range] at hc hidx'
    rw [List.mem_filter, List.mem_range] at hk
    have hA : 0 < Aprev := by rw [hAprev]; exact hA_pos
    have hp_lt : c * E + k < blocks.length := by
      rw [hlen, hstep_B]
      calc c * E + k < c * E + E := by omega
        _ = (c + 1) * E := by ring
        _ ≤ B_fn q n (ℓ + 1) * E := Nat.mul_le_mul_right E hc
    rw [hL_supp_len]
    calc (c * E + k) * Aprev + idx' < (c * E + k) * Aprev + Aprev := by omega
      _ = (c * E + k + 1) * Aprev := by ring
      _ ≤ blocks.length * Aprev := Nat.mul_le_mul_right Aprev hp_lt
  have hrawNext_nodup : (rawNext.flatMap (fun b => b.flatMap Prod.snd)).Nodup := by
    rw [hrawNext_supp]
    exact nodup_flatMap_of_nodup_flatten L_supp (by rw [hL_supp_flat]; exact hnodup) idxs hidxs_nodup hidxs_bound
  have hrawNext_bound : ∀ i ∈ rawNext.flatMap (fun b => b.flatMap Prod.snd), i < B_fn q n 0 := by
    intro i hi
    rw [hrawNext_supp] at hi
    obtain ⟨x, hx, hiL⟩ := List.mem_flatMap.1 hi
    have hxm := hidxs_bound x hx
    have hi_flat : i ∈ L_supp.flatten := by
      rw [List.mem_flatten]
      refine ⟨L_supp.getD x [], ?_, hiL⟩
      rw [List.getD_eq_getElem _ _ hxm]
      exact List.getElem_mem hxm
    rw [hL_supp_flat] at hi_flat
    exact hbound i hi_flat
  have hrawNext_supp_len : (rawNext.flatMap (fun b => b.map (fun e => e.2.length))).sum ≤ m := by
    have hsum_eq : (rawNext.flatMap (fun b => b.map (fun e => e.2.length))).sum =
        (rawNext.flatMap (fun b => b.flatMap Prod.snd)).length := by
      clear * -
      induction rawNext with
      | nil => rfl
      | cons b bs ih =>
        simp only [List.flatMap_cons, List.sum_append, List.length_append, ih]
        congr 1
        induction b with
        | nil => rfl
        | cons e es ihb =>
          rw [List.map_cons, List.sum_cons, List.flatMap_cons, List.length_append, ihb]
    rw [hsum_eq]
    exact (nodup_le_bound hrawNext_nodup (B_fn q n 0) hrawNext_bound).trans hB0_le
  have hrawNext_sum_len : (rawNext.map List.length).sum ≤ q * m := by
    have hmap : rawNext.map List.length = List.replicate (B_fn q n (ℓ + 1)) (A_fn q (ℓ + 1)) := by
      apply List.eq_replicate_iff.2
      refine ⟨by simp [hrawNext_len], fun r hr => ?_⟩
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hr
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
      rw [List.mem_range] at hc
      exact (hbuild_spec c hc).1
    rw [hmap, List.sum_replicate, smul_eq_mul]
    have h1 : B_fn q n (ℓ + 1) * A_fn q (ℓ + 1) ≤ (q - 1) * B_fn q n ℓ := by
      have hA_succ : A_fn q (ℓ + 1) = (q - 1) * A_fn q ℓ := by simp [A_fn, pow_succ']
      rw [hA_succ, B_fn_step n ℓ hℓ]
      calc B_fn q n (ℓ + 1) * ((q - 1) * A_fn q ℓ)
          = (q - 1) * (B_fn q n (ℓ + 1) * A_fn q ℓ) := by ring
        _ ≤ (q - 1) * (B_fn q n (ℓ + 1) * (A_fn q ℓ * (n + 1))) := by
            gcongr; exact Nat.le_mul_of_pos_right _ (by omega)
    calc B_fn q n (ℓ + 1) * A_fn q (ℓ + 1) ≤ (q - 1) * B_fn q n ℓ := h1
      _ ≤ q * B_fn q n 0 := Nat.mul_le_mul (Nat.sub_le q 1) hB_le
      _ ≤ q * m := Nat.mul_le_mul_left q hB0_le
  have hok : okBlocks (List.range L).length q n m rawNext = true := by
    unfold okBlocks
    simp only [List.length_range, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨⟨⟨⟨⟨⟨hqL.le, hnL.le⟩, hmL.le⟩, by rw [hrawNext_len]; exact hB_succ_le.trans hB0_le⟩,
      hrawNext_sum_len⟩, hrawNext_supp_len⟩, fun b hb e he => ?_⟩
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
    rw [List.mem_range] at hc
    have he_spec := (hbuild_spec c hc).2.1 e he
    have hi_le : ∀ i ∈ e.2, i ≤ m := fun i hi => by
      have hi_mem : i ∈ rawNext.flatMap (fun b => b.flatMap Prod.snd) :=
        List.mem_flatMap.2 ⟨_, List.mem_map.2 ⟨c, List.mem_range.2 hc, rfl⟩,
          List.mem_flatMap.2 ⟨e, he, hi⟩⟩
      exact (hrawNext_bound i hi_mem).le.trans hB0_le
    exact ⟨⟨he_spec.1.le, fun a ha => (he_spec.2.1 a ha).le⟩, hi_le⟩
  have hstep_eq : levelStep (List.range L) (List.range q) (List.range n) q n m blocks x_step = rawNext := by
    unfold levelStep
    dsimp only [Aprev, E]
    rw [hnumChunks, hncRange]
    exact if_pos hok
  rw [hstep_eq]
  refine ⟨hrawNext_len, ?_, hrawNext_nodup, hrawNext_bound, ?_, ?_, ?_⟩
  · intro b hb
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
    exact (hbuild_spec c (List.mem_range.1 hc)).1
  · intro b hb e he
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
    exact (hbuild_spec c (List.mem_range.1 hc)).2.1 e he
  · intro b hb
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
    exact (hbuild_spec c (List.mem_range.1 hc)).2.2.1
  · intro b hb j a jn
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
    exact (hbuild_spec c (List.mem_range.1 hc)).2.2.2 j a jn

theorem levelLoop_spec {q n m : ℕ} [Fact q.Prime] (hq : 3 ≤ q) (hn : 1 ≤ n)
    (hm : q ^ (q ^ 2) * (n + 1) ^ (q - 1) ≤ m) (h : Fin m → Fin n → ZMod q) :
    let raw := F3SubsetSum.unaryD q ++ F3SubsetSum.Supplement.encodeSubsetSumInstance h
    let L := raw.length
    let allRange := List.range L
    let nums := parseNums raw
    let q' := nums.getD 0 0
    let n' := nums.getD 1 0
    let m' := nums.getD 2 0
    let ent := nums.drop 3
    let qRange := allRange.take q'
    let nRange := allRange.take n'
    let mRange := allRange.take m'
    let m_q1 := ((qRange.drop 1).foldl (fun acc _ =>
      (mulCap (m' + 1) acc.1 (mulCap (m' + 1) acc.2 (n' + 1)), mulCap (m' + 1) acc.2 (q' - 1))) (1, 1)).1
    let H := mRange.map (fun i => (ent.drop (i * n')).take n')
    let blocks0 : List Block := (allRange.take m_q1).map (fun i => [(H.getD i [], [i])])
    LevelInv n m h (q - 1) (levelLoop allRange qRange nRange q' n' m' blocks0) := by
  intro raw L allRange nums q' n' m' ent qRange nRange mRange m_q1 H blocks0
  have hval := evalUniv_valid_true hq hn hm h
  rcases hval.1 with ⟨hq', hn', hm', hm_q1, _⟩
  have hlen := length_inst_ge h
  have hqL : q < L := by dsimp [L, raw]; omega
  have hnL : n < L := by dsimp [L, raw]; omega
  have hmL : m < L := by dsimp [L, raw]; omega
  have hb0 : LevelInv n m h 0 blocks0 := blocks0_inv hq hn hm h
  have hqRange : allRange.take q = List.range q := by dsimp [allRange]; rw [List.take_range, min_eq_left hqL.le]
  have hnRange : allRange.take n = List.range n := by dsimp [allRange]; rw [List.take_range, min_eq_left hnL.le]
  have hloop_eq : levelLoop allRange qRange nRange q' n' m' blocks0 =
      ((List.range q).drop 1).foldl (levelStep (List.range L) (List.range q) (List.range n) q n m) blocks0 := by
    unfold levelLoop
    dsimp only [qRange, nRange, allRange, q', n', m'] at hq' hn' hm' ⊢
    rw [hq', hn', hm', hqRange, hnRange]
  rw [hloop_eq]
  have hstep_gen : ∀ l : List ℕ, ∀ (ℓ : ℕ), ℓ + l.length ≤ q - 1 → ∀ b, LevelInv n m h ℓ b →
      LevelInv n m h (ℓ + l.length) (l.foldl (levelStep (List.range L) (List.range q) (List.range n) q n m) b) := by
    intro l
    induction l with
    | nil => intro ℓ _ b hb; simpa using hb
    | cons x l ih =>
      intro ℓ hle b hb
      rw [List.length_cons] at hle
      rw [List.foldl_cons, List.length_cons]
      have hℓ_lt : ℓ < q - 1 := by omega
      have hnext := levelStep_preserves hq hqL hn hnL hm hmL h hℓ_lt b hb x
      have hrec := ih (ℓ + 1) (by omega) _ hnext
      rwa [show ℓ + 1 + l.length = ℓ + (l.length + 1) by omega] at hrec
  have hres := hstep_gen ((List.range q).drop 1) 0 (by simp) blocks0 hb0
  simpa using hres

end LevelLoop

/-! ## Readout Bijection, Correctness, and `alg` -/

section Readout

open F3SubsetSum F3SubsetSum.Supplement

theorem qPowersList_fold_eq (q qPow : ℕ) (hq : 1 ≤ q) (hqPow : q ^ (q - 1) ≤ qPow) :
    ∀ (l : List ℕ) (r : ℕ) (pref : List ℕ), r + l.length ≤ q - 1 →
      l.foldl (fun acc _ => (min (acc.1 * q) (qPow + 1), acc.2 ++ [acc.1])) (q ^ r, pref) =
        (q ^ (r + l.length), pref ++ (List.range l.length).map (fun i => q ^ (r + i))) := by
  intro l
  induction l with
  | nil =>
    intro r pref _
    simp
  | cons x l ih =>
    intro r pref hle
    rw [List.length_cons] at hle
    simp only [List.foldl_cons, List.length_cons]
    have hpow_le : q ^ (r + 1) ≤ qPow :=
      (Nat.pow_le_pow_right hq (by omega : r + 1 ≤ q - 1)).trans hqPow
    have hmin : min (q ^ r * q) (qPow + 1) = q ^ (r + 1) := by
      rw [← pow_succ]; exact min_eq_left (by omega)
    rw [hmin]
    have hih := ih (r + 1) (pref ++ [q ^ r]) (by omega)
    rw [hih, show r + 1 + l.length = r + (l.length + 1) by omega]
    congr 1
    rw [List.range_succ_eq_map, List.map_cons, List.map_map,
      List.append_assoc, List.cons_append, List.nil_append]
    simp only [Nat.add_zero]
    congr 2
    exact List.map_congr_left fun i _ => by
      dsimp only [Function.comp_apply]
      rw [Nat.add_assoc, Nat.add_comm 1 i]

theorem qPowersList_eq {q qPow : ℕ} (hq : 3 ≤ q) (hqPow : q ^ (q - 1) ≤ qPow) :
    qPowersList (List.range q) q qPow = (List.range (q - 1)).map (fun i => q ^ i) := by
  unfold qPowersList
  have hlen : ((List.range q).drop 1).length = q - 1 := by simp
  have hf := qPowersList_fold_eq q qPow (by omega) hqPow ((List.range q).drop 1) 0 [] (by omega)
  have hsnd := congrArg Prod.snd hf
  simpa [hlen] using hsnd

theorem evalTreeAt_len (q : ℕ) (qPowers : List ℕ) (t : ℕ) :
    (evalTreeAt q qPowers t).length = qPowers.length := by
  simp [evalTreeAt]

theorem evalTreeAt_getD {q : ℕ} (hq : 0 < q) (t i : ℕ) (hi : i < q - 1) :
    (evalTreeAt q ((List.range (q - 1)).map (fun j => q ^ j)) t).getD i 0 = (t / q ^ i) % q := by
  unfold evalTreeAt
  have hlen : i < (((List.range (q - 1)).map (fun j => q ^ j)).map
      (fun p => if p == 0 || q == 0 then 0 else (t / p) % q)).length := by
    simp [hi]
  rw [List.getD_eq_getElem _ _ hlen, List.getElem_map, List.getElem_map, List.getElem_range]
  simp [hq.ne']

def baseQVal (q : ℕ) (d : ℕ → ℕ) (ℓ : ℕ) : ℕ :=
  ∑ j ∈ Finset.range ℓ, d j * q ^ j

theorem baseQVal_lt {q : ℕ} (d : ℕ → ℕ) :
    ∀ ℓ, (∀ j < ℓ, d j < q) → baseQVal q d ℓ < q ^ ℓ := by
  intro ℓ hd
  induction ℓ with
  | zero => simp [baseQVal]
  | succ ℓ ih =>
    unfold baseQVal at ih ⊢
    rw [Finset.sum_range_succ]
    have h1 := ih (fun j hj => hd j (by omega))
    have h2 : d ℓ < q := hd ℓ (by omega)
    calc ∑ x ∈ Finset.range ℓ, d x * q ^ x + d ℓ * q ^ ℓ
        < q ^ ℓ + d ℓ * q ^ ℓ := by omega
      _ = (d ℓ + 1) * q ^ ℓ := by ring
      _ ≤ q * q ^ ℓ := Nat.mul_le_mul_right _ h2
      _ = q ^ (ℓ + 1) := by rw [pow_succ']

theorem baseQVal_digit {q : ℕ} (hq : 0 < q) :
    ∀ k ℓ (d : ℕ → ℕ), k < ℓ → (∀ j < ℓ, d j < q) →
      (baseQVal q d ℓ / q ^ k) % q = d k := by
  intro k
  induction k with
  | zero =>
    intro ℓ d hk hd
    rcases ℓ with _ | ℓ
    · omega
    · unfold baseQVal
      rw [Finset.sum_range_succ', pow_zero, Nat.mul_one, Nat.div_one]
      have hfactor : ∑ j ∈ Finset.range ℓ, d (j + 1) * q ^ (j + 1) =
          q * ∑ j ∈ Finset.range ℓ, d (j + 1) * q ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [pow_succ']; ring
      rw [hfactor, Nat.mul_add_mod, Nat.mod_eq_of_lt (hd 0 (by omega))]
  | succ k ih =>
    intro ℓ d hk hd
    rcases ℓ with _ | ℓ
    · omega
    · unfold baseQVal
      rw [Finset.sum_range_succ', pow_zero, Nat.mul_one]
      have hfactor : ∑ j ∈ Finset.range ℓ, d (j + 1) * q ^ (j + 1) =
          q * ∑ j ∈ Finset.range ℓ, d (j + 1) * q ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [pow_succ']; ring
      rw [hfactor, pow_succ', ← Nat.div_div_eq_div_mul,
        Nat.mul_add_div hq, Nat.div_eq_of_lt (hd 0 (by omega)), add_zero]
      exact ih ℓ (fun j => d (j + 1)) (by omega) (fun j hj => hd (j + 1) (by omega))

theorem baseQ_reconstruct {q : ℕ} :
    ∀ ℓ t, t < q ^ ℓ → baseQVal q (fun j => (t / q ^ j) % q) ℓ = t := by
  intro ℓ
  induction ℓ with
  | zero => intro t ht; simp at ht; simp [ht, baseQVal]
  | succ ℓ ih =>
    intro t ht
    have hlt : t / q < q ^ ℓ := by rw [pow_succ'] at ht; exact Nat.div_lt_of_lt_mul ht
    have hih := ih (t / q) hlt
    unfold baseQVal at hih ⊢
    rw [Finset.sum_range_succ']
    dsimp only
    rw [pow_zero, Nat.mul_one, Nat.div_one]
    have hsum : ∑ j ∈ Finset.range ℓ, ((t / q ^ (j + 1)) % q) * q ^ (j + 1) =
        q * ∑ j ∈ Finset.range ℓ, (((t / q) / q ^ j) % q) * q ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_succ', ← Nat.div_div_eq_div_mul]
      ring
    rw [hsum, hih]
    exact Nat.div_add_mod t q

theorem eG_coe {q : ℕ} [Fact q.Prime] (hq : 3 ≤ q) (j : Fin (q - 1)) :
    (T11A.eG q hq j).1 = ((j.1 + 1 : ℕ) : ZMod q) := rfl

theorem eG_val {q : ℕ} [Fact q.Prime] (hq : 3 ≤ q) (j : Fin (q - 1)) :
    (T11A.eG q hq j).1.val = j.1 + 1 := by
  rw [eG_coe, ZMod.val_natCast_of_lt (by omega)]

theorem eG_mk_val_pred {q : ℕ} [Fact q.Prime] (hq : 3 ≤ q) (v : T11A.U (0 : ZMod q)) :
    T11A.eG q hq ⟨v.1.val - 1, (val_pred_lt (by omega) v).2⟩ = v := by
  apply Subtype.ext
  have h1 := (val_pred_lt (by omega) v).1
  rw [eG_coe, show v.1.val - 1 + 1 = v.1.val by omega, ZMod.natCast_zmod_val]

def EOfT (q t : ℕ) : T11A.U (0 : ZMod q) → ZMod q :=
  fun v => (((t / q ^ (v.1.val - 1)) % q : ℕ) : ZMod q)

def tOfE (q : ℕ) [Fact q.Prime] (hq : 3 ≤ q) (E : T11A.U (0 : ZMod q) → ZMod q) : ℕ :=
  baseQVal q (fun j => if hj : j < q - 1 then (E (T11A.eG q hq ⟨j, hj⟩)).val else 0) (q - 1)

theorem tOfE_lt {q : ℕ} [Fact q.Prime] (hq : 3 ≤ q) (E : T11A.U (0 : ZMod q) → ZMod q) :
    tOfE q hq E < q ^ (q - 1) := by
  apply baseQVal_lt
  intro j hj
  simp only [hj, ↓reduceDIte]
  exact ZMod.val_lt _

theorem EOfT_tOfE {q : ℕ} [Fact q.Prime] (hq : 3 ≤ q) (E : T11A.U (0 : ZMod q) → ZMod q) :
    EOfT q (tOfE q hq E) = E := by
  funext v
  unfold EOfT tOfE
  have hv := val_pred_lt (by omega : 2 ≤ q) v
  have hdig := baseQVal_digit (by omega : 0 < q) (v.1.val - 1) (q - 1)
    (fun j => if hj : j < q - 1 then (E (T11A.eG q hq ⟨j, hj⟩)).val else 0) hv.2
    (fun j hj => by simp only [hj, ↓reduceDIte]; exact ZMod.val_lt _)
  rw [hdig]
  simp only [hv.2, ↓reduceDIte, eG_mk_val_pred, ZMod.natCast_zmod_val]

theorem tOfE_EOfT {q : ℕ} [Fact q.Prime] (hq : 3 ≤ q) {t : ℕ} (ht : t < q ^ (q - 1)) :
    tOfE q hq (EOfT q t) = t := by
  unfold tOfE
  have hcongr : baseQVal q (fun j => if hj : j < q - 1 then (EOfT q t (T11A.eG q hq ⟨j, hj⟩)).val else 0) (q - 1) =
      baseQVal q (fun j => (t / q ^ j) % q) (q - 1) := by
    unfold baseQVal
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    simp only [hj, ↓reduceDIte, EOfT, eG_val]
    rw [show j + 1 - 1 = j by omega, ZMod.val_natCast_of_lt (Nat.mod_lt _ (by omega))]
  rw [hcongr]
  exact baseQ_reconstruct (q - 1) t ht

theorem foldl_step_evalTreeAt {q : ℕ} [Fact q.Prime] (hq : 3 ≤ q) (t : ℕ) :
    ∀ (l : List ℕ) (x : ℕ), x < q →
      l.foldl (fun a _ => if a == 0 then 0 else
        (evalTreeAt q ((List.range (q - 1)).map (fun i => q ^ i)) t).getD (a - 1) 0) x =
        ((T11A.stepFn (0 : ZMod q) (EOfT q t))^[l.length] (x : ZMod q)).val := by
  intro l
  induction l with
  | nil =>
    intro x hx
    simp [ZMod.val_natCast_of_lt hx]
  | cons _ l ih =>
    intro x hx
    simp only [List.foldl_cons, List.length_cons, Function.iterate_succ_apply]
    by_cases hx0 : x = 0
    · subst hx0
      simp only [beq_self_eq_true, ↓reduceIte, Nat.cast_zero]
      have hs : T11A.stepFn (0 : ZMod q) (EOfT q t) 0 = 0 := by simp [T11A.stepFn]
      rw [hs]
      simpa using ih 0 (by omega)
    · have hne : (x : ZMod q) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        exact Nat.not_dvd_of_pos_of_lt (by omega) hx
      have hget := evalTreeAt_getD (by omega : 0 < q) t (x - 1) (by omega)
      have hval_lt : (t / q ^ (x - 1)) % q < q := Nat.mod_lt _ (by omega)
      have hif : (if (x == 0) = true then 0 else
          (evalTreeAt q ((List.range (q - 1)).map (fun i => q ^ i)) t).getD (x - 1) 0) =
          (t / q ^ (x - 1)) % q := by
        rw [if_neg (by simp [hx0]), hget]
      rw [hif]
      have hstep : T11A.stepFn (0 : ZMod q) (EOfT q t) (x : ZMod q) =
          (((t / q ^ (x - 1)) % q : ℕ) : ZMod q) := by
        simp only [T11A.stepFn, hne, ↓reduceDIte, EOfT, ZMod.val_natCast_of_lt hx]
      rw [hstep]
      exact ih ((t / q ^ (x - 1)) % q) hval_lt

theorem list_drop_one_range_eq_finRange {q : ℕ} (hq : 1 ≤ q) :
    (List.range q).drop 1 = (List.finRange (q - 1)).map (fun j : Fin (q - 1) => j.1 + 1) := by
  have hq' : q = (q - 1) + 1 := by omega
  conv_lhs => rw [hq', List.range_succ_eq_map]
  simp only [List.drop_succ_cons, List.drop_zero, ← List.map_coe_finRange_eq_range, List.map_map]
  rfl

theorem isRootedTreeBool_iff {q : ℕ} [Fact q.Prime] (hq : 3 ≤ q) (t : ℕ) :
    isRootedTreeBool (List.range q) (evalTreeAt q ((List.range (q - 1)).map (fun i => q ^ i)) t) = true ↔
      T11A.IsRootedTree (0 : ZMod q) (EOfT q t) := by
  unfold isRootedTreeBool T11A.IsRootedTree
  rw [List.all_eq_true]
  have hcard : Fintype.card (T11A.U (0 : ZMod q)) = q - 1 := T11A.card_G q
  have hlen : ((List.range q).drop 1).length = q - 1 := by simp
  constructor
  · intro hall v
    have hv := val_pred_lt (by omega : 2 ≤ q) v
    have hmem : v.1.val ∈ (List.range q).drop 1 := by
      rw [list_drop_one_range_eq_finRange (by omega), List.mem_map]
      exact ⟨⟨v.1.val - 1, hv.2⟩, List.mem_finRange _, by have h1 := hv.1; dsimp only; omega⟩
    have h0 := beq_iff_eq.mp (hall v.1.val hmem)
    rw [foldl_step_evalTreeAt hq t _ v.1.val (ZMod.val_lt _), hlen, ZMod.natCast_zmod_val] at h0
    rw [hcard, ← ZMod.natCast_zmod_val ((T11A.stepFn 0 (EOfT q t))^[q - 1] v.1), h0, Nat.cast_zero]
  · intro hrt v hv
    rw [list_drop_one_range_eq_finRange (by omega), List.mem_map] at hv
    obtain ⟨j, _, rfl⟩ := hv
    have hne : ((j.1 + 1 : ℕ) : ZMod q) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    have h1 := hrt ⟨((j.1 + 1 : ℕ) : ZMod q), hne⟩
    rw [hcard] at h1
    apply beq_iff_eq.mpr
    rw [foldl_step_evalTreeAt hq t _ (j.1 + 1) (by omega), hlen, h1, ZMod.val_zero]

theorem foldl_treeIdx_eq {q bound t : ℕ} [Fact q.Prime] (hq : 3 ≤ q)
    (hbound : A_fn q (q - 1) ≤ bound) (hE : T11A.IsRootedTree (0 : ZMod q) (EOfT q t)) :
    ∀ (js : List (Fin (q - 1))) (r acc : ℕ), r + js.length = q - 1 → acc < A_fn q r →
      js.foldl (fun a j =>
        let ev := (evalTreeAt q ((List.range (q - 1)).map (fun i => q ^ i)) t).getD j.1 0
        let av := if q == 0 then 0 else (j.1 + 1 + (q - ev % q)) % q
        min (a * (q - 1) + (av - 1)) bound) acc =
      js.foldl (fun a j => a * (q - 1) + ((T11A.treeToA q hq (EOfT q t) hE j).1.val - 1)) acc := by
  intro js
  induction js with
  | nil => intro r acc _ _; simp
  | cons j js ih =>
    intro r acc hr hacc
    rw [List.length_cons] at hr
    simp only [List.foldl_cons]
    have hj_lt : j.1 < q - 1 := j.2
    have hev : (evalTreeAt q ((List.range (q - 1)).map (fun i => q ^ i)) t).getD j.1 0 =
        (t / q ^ j.1) % q := evalTreeAt_getD (by omega : 0 < q) t j.1 hj_lt
    have hev_lt : (t / q ^ j.1) % q < q := Nat.mod_lt _ (by omega)
    have hev_mod : ((t / q ^ j.1) % q) % q = (t / q ^ j.1) % q := Nat.mod_eq_of_lt hev_lt
    have hav : (j.1 + 1 + (q - (t / q ^ j.1) % q)) % q =
        (T11A.treeToA q hq (EOfT q t) hE j).1.val := by
      have hcast : ((j.1 + 1 + (q - (t / q ^ j.1) % q) : ℕ) : ZMod q) =
          (T11A.treeToA q hq (EOfT q t) hE j).1 := by
        simp only [T11A.treeToA, eG_coe, EOfT, ZMod.val_natCast_of_lt (by omega : j.1 + 1 < q)]
        rw [show j.1 + 1 - 1 = j.1 by omega, Nat.cast_add (j.1 + 1),
          Nat.cast_sub hev_lt.le, ZMod.natCast_self]
        ring
      rw [← ZMod.val_natCast, hcast]
    have hpred := (val_pred_lt (by omega : 2 ≤ q) (T11A.treeToA q hq (EOfT q t) hE j)).2
    have hstep_lt : acc * (q - 1) + ((T11A.treeToA q hq (EOfT q t) hE j).1.val - 1) < A_fn q (r + 1) := by
      unfold A_fn at hacc ⊢
      rw [pow_succ]
      have h1 : acc + 1 ≤ (q - 1) ^ r := hacc
      calc acc * (q - 1) + ((T11A.treeToA q hq (EOfT q t) hE j).1.val - 1)
          < acc * (q - 1) + (q - 1) := by omega
        _ = (acc + 1) * (q - 1) := by ring
        _ ≤ (q - 1) ^ r * (q - 1) := Nat.mul_le_mul_right _ h1
    have hA_le : A_fn q (r + 1) ≤ bound := by
      refine le_trans ?_ hbound
      unfold A_fn
      exact Nat.pow_le_pow_right (by omega) (by omega)
    have hmin : min (acc * (q - 1) + ((T11A.treeToA q hq (EOfT q t) hE j).1.val - 1)) bound =
        acc * (q - 1) + ((T11A.treeToA q hq (EOfT q t) hE j).1.val - 1) :=
      min_eq_left (hstep_lt.le.trans hA_le)
    have hhead : min (acc * (q - 1) + ((if (q == 0) = true then 0 else
        (j.1 + 1 + (q - (evalTreeAt q ((List.range (q - 1)).map (fun i => q ^ i)) t).getD j.1 0 % q)) % q) - 1)) bound =
        acc * (q - 1) + ((T11A.treeToA q hq (EOfT q t) hE j).1.val - 1) := by
      rw [if_neg (by simp; omega), hev, hev_mod, hav, hmin]
    rw [hhead]
    exact ih (r + 1) _ (by omega) hstep_lt

theorem treeIdx_eq_idxOfA {q bound t : ℕ} [Fact q.Prime] (hq : 3 ≤ q)
    (hbound : A_fn q (q - 1) ≤ bound) (hE : T11A.IsRootedTree (0 : ZMod q) (EOfT q t)) :
    treeIdx (List.range q) q bound (evalTreeAt q ((List.range (q - 1)).map (fun i => q ^ i)) t) =
      idxOfA q (q - 1) (T11A.treeToA q hq (EOfT q t) hE) := by
  unfold treeIdx idxOfA
  rw [list_drop_one_range_eq_finRange (by omega), List.foldl_map]
  exact foldl_treeIdx_eq hq hbound hE (List.finRange (q - 1)) 0 0 (by simp) (by simp [A_fn])

theorem list_range_sum_eq_fin {M : Type*} [AddCommMonoid M] (N : ℕ) (f : ℕ → M) :
    ((List.range N).map f).sum = ∑ t : Fin N, f t.1 := by
  rw [← List.map_coe_finRange_eq_range, List.map_map,
    list_map_sum_eq_finset _ (List.nodup_finRange _), List.toFinset_finRange]
  rfl

theorem readout_props {q n m : ℕ} [Fact q.Prime] (hq : 3 ≤ q) (hn : 1 ≤ n)
    (hm : q ^ (q ^ 2) * (n + 1) ^ (q - 1) ≤ m) (h : Fin m → Fin n → ZMod q) :
    let raw := unaryD q ++ encodeSubsetSumInstance h
    let L := raw.length
    let allRange := List.range L
    let nums := parseNums raw
    let q' := nums.getD 0 0
    let n' := nums.getD 1 0
    let m' := nums.getD 2 0
    let ent := nums.drop 3
    let qRange := allRange.take q'
    let nRange := allRange.take n'
    let mRange := allRange.take m'
    let m_q1 := ((qRange.drop 1).foldl (fun acc _ =>
      (mulCap (m' + 1) acc.1 (mulCap (m' + 1) acc.2 (n' + 1)), mulCap (m' + 1) acc.2 (q' - 1))) (1, 1)).1
    let qPow := (qRange.drop 1).foldl (fun acc _ => mulCap (m' + 1) acc q') 1
    let H := mRange.map (fun i => (ent.drop (i * n')).take n')
    let blocks0 : List Block := (allRange.take m_q1).map (fun i => [(H.getD i [], [i])])
    let finalBlock := (levelLoop allRange qRange nRange q' n' m' blocks0).getD 0 []
    let sel := readout allRange qRange q' qPow finalBlock
    sel.Nodup ∧ (∀ i ∈ sel, i < m) ∧ sel ≠ [] ∧
      (∀ j : Fin n, ∑ i ∈ sel.toFinset, (if hi : i < m then h ⟨i, hi⟩ j else 0) = 0) := by
  intro raw L allRange nums q' n' m' ent qRange nRange mRange m_q1 qPow H blocks0 finalBlock sel
  have hval := evalUniv_valid_true hq hn hm h
  rcases hval.1 with ⟨hq', hn', hm', hm_q1, hqPow_eq⟩
  have hlen := length_inst_ge h
  have hqL : q < L := by dsimp [L, raw]; omega
  have hmL : m < L := by dsimp [L, raw]; omega
  have hqRange : qRange = List.range q := by
    dsimp [qRange, allRange, q']; rw [hq', List.take_range, min_eq_left hqL.le]
  have hqPow_le_m : qPow ≤ m := by
    dsimp [qPow]; rw [hqPow_eq]; exact q_pow_le hq hm
  have hqPow_range : allRange.take qPow = List.range qPow := by
    dsimp [allRange]; rw [List.take_range, min_eq_left (hqPow_le_m.trans hmL.le)]
  have hinv := levelLoop_spec hq hn hm h
  dsimp only at hinv
  rcases hinv with ⟨hfl_len, hblen, hflat_nodup, hbound, hentry, hnonempty, haxis⟩
  have hB_final : B_fn q n (q - 1) = 1 := by simp [B_fn, remExp]
  have hfl_len1 : (levelLoop allRange qRange nRange q' n' m' blocks0).length = 1 := by
    rw [hfl_len, hB_final]
  have hfb_mem : finalBlock ∈ levelLoop allRange qRange nRange q' n' m' blocks0 := by
    dsimp only [finalBlock]
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact List.getElem_mem (by omega)
  have hfb_len : finalBlock.length = A_fn q (q - 1) := hblen finalBlock hfb_mem
  have hfl_eq : levelLoop allRange qRange nRange q' n' m' blocks0 = [finalBlock] := by
    obtain ⟨b, hb⟩ := List.length_eq_one_iff.1 hfl_len1
    have hget : finalBlock = b := by dsimp only [finalBlock]; rw [hb]; rfl
    rw [hb, hget]
  have hfb_flat_nodup : (finalBlock.flatMap Prod.snd).Nodup := by
    rw [hfl_eq] at hflat_nodup
    simpa using hflat_nodup
  have hfb_snd_nodup : ∀ idx < finalBlock.length, (finalBlock.getD idx ([], [])).2.Nodup := by
    intro idx hidx
    have hfl : finalBlock.flatMap Prod.snd = (finalBlock.map Prod.snd).flatten :=
      flatMap_eq_flatten_map finalBlock Prod.snd
    rw [hfl] at hfb_flat_nodup
    have hnd := flatten_nodup_mem (finalBlock.map Prod.snd) hfb_flat_nodup idx (by simpa using hidx)
    rw [List.getD_eq_getElem _ _ (by simpa using hidx), List.getElem_map,
      ← List.getD_eq_getElem _ _ hidx] at hnd
    exact hnd
  have hfb_snd_disjoint : ∀ i < finalBlock.length, ∀ j < finalBlock.length, i ≠ j →
      List.Disjoint (finalBlock.getD i ([], [])).2 (finalBlock.getD j ([], [])).2 := by
    intro i hi j hj hij
    have hfl : finalBlock.flatMap Prod.snd = (finalBlock.map Prod.snd).flatten :=
      flatMap_eq_flatten_map finalBlock Prod.snd
    rw [hfl] at hfb_flat_nodup
    have hd := flatten_nodup_disjoint (finalBlock.map Prod.snd) hfb_flat_nodup i (by simpa using hi)
      j (by simpa using hj) hij
    rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getD_eq_getElem _ _ (by simpa using hj),
      List.getElem_map, List.getElem_map, ← List.getD_eq_getElem _ _ hi,
      ← List.getD_eq_getElem _ _ hj] at hd
    exact hd
  have hqP_list : qPowersList qRange q' qPow = (List.range (q - 1)).map (fun i => q ^ i) := by
    rw [hqRange]
    dsimp only [q', qPow]
    rw [hqPow_eq, hq']
    exact qPowersList_eq hq le_rfl
  have hsel_eq : sel = (List.range (q ^ (q - 1))).flatMap (fun t =>
      let E_vals := evalTreeAt q ((List.range (q - 1)).map (fun i => q ^ i)) t
      if isRootedTreeBool (List.range q) E_vals then
        (finalBlock.getD (treeIdx (List.range q) q finalBlock.length E_vals) ([], [])).2
      else []) := by
    dsimp only [sel]
    unfold readout
    rw [hqP_list, hqPow_range, hqRange]
    dsimp only [q', qPow]
    rw [hqPow_eq, hq']
  have hB0_le : B_fn q n 0 ≤ m := B_fn_zero_le hq hm
  have hnodup : sel.Nodup := by
    rw [hsel_eq]
    refine nodup_flatMap_inj List.nodup_range (fun t ht => ?_) (fun t₁ ht₁ t₂ ht₂ x hx₁ hx₂ => ?_)
    · dsimp only
      split_ifs with hrt
      · have hE : T11A.IsRootedTree (0 : ZMod q) (EOfT q t) := (isRootedTreeBool_iff hq t).1 hrt
        rw [treeIdx_eq_idxOfA hq hfb_len.ge hE]
        exact hfb_snd_nodup _ (by rw [hfb_len]; exact idxOfA_lt hq (q - 1) _)
      · exact List.nodup_nil
    · dsimp only at hx₁ hx₂
      split_ifs at hx₁ with hrt₁ <;> [skip; simp at hx₁]
      split_ifs at hx₂ with hrt₂ <;> [skip; simp at hx₂]
      have hE₁ := (isRootedTreeBool_iff hq t₁).1 hrt₁
      have hE₂ := (isRootedTreeBool_iff hq t₂).1 hrt₂
      rw [treeIdx_eq_idxOfA hq hfb_len.ge hE₁] at hx₁
      rw [treeIdx_eq_idxOfA hq hfb_len.ge hE₂] at hx₂
      have hlt₁ : idxOfA q (q - 1) (T11A.treeToA q hq (EOfT q t₁) hE₁) < finalBlock.length := by
        rw [hfb_len]; exact idxOfA_lt hq (q - 1) _
      have hlt₂ : idxOfA q (q - 1) (T11A.treeToA q hq (EOfT q t₂) hE₂) < finalBlock.length := by
        rw [hfb_len]; exact idxOfA_lt hq (q - 1) _
      have hidx_eq : idxOfA q (q - 1) (T11A.treeToA q hq (EOfT q t₁) hE₁) =
          idxOfA q (q - 1) (T11A.treeToA q hq (EOfT q t₂) hE₂) := by
        by_contra hne
        exact hfb_snd_disjoint _ hlt₁ _ hlt₂ hne hx₁ hx₂
      have hA_eq := idxOfA_inj hq _ _ _ hidx_eq
      have hE_eq := T11A.treeToA_inj q hq _ _ hA_eq
      rw [List.mem_range] at ht₁ ht₂
      have ht_eq := congrArg (tOfE q hq) hE_eq
      rwa [tOfE_EOfT hq ht₁, tOfE_EOfT hq ht₂] at ht_eq
  have hlt_m : ∀ i ∈ sel, i < m := by
    intro i hi
    rw [hsel_eq, List.mem_flatMap] at hi
    obtain ⟨t, _, hi'⟩ := hi
    dsimp only at hi'
    split_ifs at hi' with hrt
    · have hE := (isRootedTreeBool_iff hq t).1 hrt
      rw [treeIdx_eq_idxOfA hq hfb_len.ge hE] at hi'
      have hidx_lt : idxOfA q (q - 1) (T11A.treeToA q hq (EOfT q t) hE) < finalBlock.length := by
        rw [hfb_len]; exact idxOfA_lt hq (q - 1) _
      have he_mem : finalBlock.getD (idxOfA q (q - 1) (T11A.treeToA q hq (EOfT q t) hE)) ([], []) ∈ finalBlock := by
        rw [List.getD_eq_getElem _ _ hidx_lt]; exact List.getElem_mem hidx_lt
      have himem : i ∈ (levelLoop allRange qRange nRange q' n' m' blocks0).flatMap (fun b => b.flatMap Prod.snd) :=
        List.mem_flatMap.2 ⟨finalBlock, hfb_mem, List.mem_flatMap.2 ⟨_, he_mem, hi'⟩⟩
      exact (hbound i himem).trans_le hB0_le
    · simp at hi'
  have hnonempty_sel : sel ≠ [] := by
    let tStar := tOfE q hq (T11A.pathTree q)
    have htStar : tStar < q ^ (q - 1) := tOfE_lt hq (T11A.pathTree q)
    have hE_star : EOfT q tStar = T11A.pathTree q := EOfT_tOfE hq (T11A.pathTree q)
    have hrt_star : T11A.IsRootedTree (0 : ZMod q) (EOfT q tStar) := by
      rw [hE_star]; exact T11A.pathTree_isRootedTree q hq
    have hbool : isRootedTreeBool (List.range q) (evalTreeAt q ((List.range (q - 1)).map (fun i => q ^ i)) tStar) = true :=
      (isRootedTreeBool_iff hq tStar).2 hrt_star
    have hidx0 : treeIdx (List.range q) q finalBlock.length
        (evalTreeAt q ((List.range (q - 1)).map (fun i => q ^ i)) tStar) = 0 := by
      rw [treeIdx_eq_idxOfA hq hfb_len.ge hrt_star]
      have htree : T11A.treeToA q hq (EOfT q tStar) hrt_star = fun _ => ⟨1, one_ne_zero⟩ := by
        funext i
        apply Subtype.ext
        have h1 := congrArg (fun g : T11A.G q => g.1) (congrFun (T11A.treeToA_pathTree q hq) i)
        simp only [T11A.treeToA] at h1 ⊢
        rw [hE_star]
        exact h1
      rw [htree]
      exact idxOfA_all_one (by omega) (q - 1)
    have hfb0 := hnonempty finalBlock hfb_mem
    obtain ⟨x0, hx0⟩ := List.exists_mem_of_ne_nil _ hfb0
    apply List.ne_nil_of_mem (a := x0)
    rw [hsel_eq, List.mem_flatMap]
    refine ⟨tStar, List.mem_range.2 htStar, ?_⟩
    dsimp only
    rw [if_pos hbool, hidx0]
    exact hx0
  have hsum0 : ∀ j : Fin n, ∑ i ∈ sel.toFinset, (if hi : i < m then h ⟨i, hi⟩ j else 0) = 0 := by
    intro j
    let g : ℕ → ZMod q := fun i => if hi : i < m then h ⟨i, hi⟩ j else 0
    change ∑ i ∈ sel.toFinset, g i = 0
    rw [← list_map_sum_eq_finset sel hnodup g, hsel_eq, flatMap_eq_flatten_map, List.map_flatten,
      List.sum_flatten, List.map_map, List.map_map, list_range_sum_eq_fin]
    have hterm : (∑ t : Fin (q ^ (q - 1)),
        ((let E_vals := evalTreeAt q ((List.range (q - 1)).map (fun i => q ^ i)) t.1;
          if isRootedTreeBool (List.range q) E_vals then
            (finalBlock.getD (treeIdx (List.range q) q finalBlock.length E_vals) ([], [])).2
          else []).map g).sum) =
        ∑ E : {E : T11A.U (0 : ZMod q) → ZMod q // T11A.IsRootedTree (0 : ZMod q) E},
          entryVec q (q - 1) finalBlock (T11A.treeToA q hq E.1 E.2) j.1 := by
      have hsplit : ∑ t : Fin (q ^ (q - 1)),
          ((let E_vals := evalTreeAt q ((List.range (q - 1)).map (fun i => q ^ i)) t.1;
            if isRootedTreeBool (List.range q) E_vals then
              (finalBlock.getD (treeIdx (List.range q) q finalBlock.length E_vals) ([], [])).2
            else []).map g).sum =
          ∑ t ∈ Finset.univ.filter (fun t : Fin (q ^ (q - 1)) =>
              isRootedTreeBool (List.range q) (evalTreeAt q ((List.range (q - 1)).map (fun i => q ^ i)) t.1) = true),
            ((finalBlock.getD (treeIdx (List.range q) q finalBlock.length
              (evalTreeAt q ((List.range (q - 1)).map (fun i => q ^ i)) t.1)) ([], [])).2.map g).sum := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun t : Fin (q ^ (q - 1)) =>
            isRootedTreeBool (List.range q) (evalTreeAt q ((List.range (q - 1)).map (fun i => q ^ i)) t.1) = true)]
        have hzero : ∑ t ∈ Finset.univ.filter (fun t : Fin (q ^ (q - 1)) =>
            ¬ isRootedTreeBool (List.range q) (evalTreeAt q ((List.range (q - 1)).map (fun i => q ^ i)) t.1) = true),
            ((let E_vals := evalTreeAt q ((List.range (q - 1)).map (fun i => q ^ i)) t.1;
              if isRootedTreeBool (List.range q) E_vals then
                (finalBlock.getD (treeIdx (List.range q) q finalBlock.length E_vals) ([], [])).2
              else []).map g).sum = 0 :=
          Finset.sum_eq_zero fun t ht => by
            rw [Finset.mem_filter] at ht
            simp [ht.2]
        rw [hzero, add_zero]
        refine Finset.sum_congr rfl fun t ht => ?_
        rw [Finset.mem_filter] at ht
        simp [ht.2]
      rw [hsplit]
      refine Finset.sum_bij (fun t ht => ⟨EOfT q t.1, (isRootedTreeBool_iff hq t.1).1 (Finset.mem_filter.1 ht).2⟩)
        ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro t₁ _ t₂ _ heq
        apply Fin.ext
        have := congrArg (tOfE q hq ∘ Subtype.val) heq
        simpa [tOfE_EOfT hq t₁.2, tOfE_EOfT hq t₂.2] using this
      · intro E _
        refine ⟨⟨tOfE q hq E.1, tOfE_lt hq E.1⟩, ?_, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, (isRootedTreeBool_iff hq _).2 ?_⟩
          rw [EOfT_tOfE hq E.1]; exact E.2
        · exact Subtype.ext (EOfT_tOfE hq E.1)
      · intro t ht
        have hE := (isRootedTreeBool_iff hq t.1).1 (Finset.mem_filter.1 ht).2
        rw [treeIdx_eq_idxOfA hq hfb_len.ge hE]
        have hidx_lt : idxOfA q (q - 1) (T11A.treeToA q hq (EOfT q t.1) hE) < finalBlock.length := by
          rw [hfb_len]; exact idxOfA_lt hq (q - 1) _
        have he_mem : finalBlock.getD (idxOfA q (q - 1) (T11A.treeToA q hq (EOfT q t.1) hE)) ([], []) ∈ finalBlock := by
          rw [List.getD_eq_getElem _ _ hidx_lt]; exact List.getElem_mem hidx_lt
        have hent_e := (hentry finalBlock hfb_mem _ he_mem).2.2 j
        change _ = (((finalBlock.getD (idxOfA q (q - 1) (T11A.treeToA q hq (EOfT q t.1) hE)) ([], [])).1.getD j.1 0 : ℕ) : ZMod q)
        rw [hent_e]
    dsimp only [Function.comp_apply]
    rw [hterm]
    exact T11A.rootedTrees_zero_sum q hq (fun a => entryVec q (q - 1) finalBlock a j.1)
      (fun j' a => by simpa [smul_eq_mul] using haxis finalBlock hfb_mem j' a j)
  exact ⟨hnodup, hlt_m, hnonempty_sel, hsum0⟩

noncomputable def alg (q : ℕ) : F3SubsetSum.Supplement.SubsetSumAlg q := fun _n m h =>
  let out := evalUniv (unaryD q ++ encodeSubsetSumInstance h)
  (Finset.univ : Finset (Fin m)).filter (fun i => out.getD i.1 false)

theorem evalUniv_encodeSubset {q n m : ℕ} [Fact q.Prime] (hq : 3 ≤ q)
    (hm : q ^ (q ^ 2) * (n + 1) ^ (q - 1) ≤ m) (h : Fin m → Fin n → ZMod q) :
    evalUniv (unaryD q ++ encodeSubsetSumInstance h) = encodeSubset (alg q n m h) := by
  by_cases hn0 : n = 0
  · subst hn0
    have hzero := evalUniv_n_zero hq hm h
    have halg : alg q 0 m h = {⟨0, by
        have hpos : 0 < q ^ (q ^ 2) * (0 + 1) ^ (q - 1) :=
          Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
        omega⟩} := by
      ext i
      simp only [alg, hzero, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      unfold encodeSubset
      rw [List.getD_eq_getElem _ _ (by simp [i.2]), List.getElem_map, List.getElem_finRange]
      simp [Fin.ext_iff]
    rw [hzero, halg]
  · have hn : 1 ≤ n := by omega
    have hval := evalUniv_valid_true hq hn hm h
    rcases hval.1 with ⟨_, _, hm', _, _⟩
    set raw := unaryD q ++ encodeSubsetSumInstance h
    have hlen_inst : q + n + m + 3 ≤ raw.length := length_inst_ge h
    have hmL : m < raw.length := by omega
    have hmRange : (List.range raw.length).take m = List.range m := by
      rw [List.take_range, min_eq_left hmL.le]
    have hout_len : (evalUniv raw).length = m := by
      unfold evalUniv
      dsimp only
      rw [hval.2, Bool.not_true, if_neg Bool.false_ne_true, hm', hmRange]
      simp
    change evalUniv raw = encodeSubset (alg q n m h)
    unfold encodeSubset
    refine List.ext_getElem (by rw [hout_len, List.length_map, List.length_finRange]) (fun i hi1 hi2 => ?_)
    rw [List.getElem_map, List.getElem_finRange]
    simp only [alg, Finset.mem_filter, Finset.mem_univ, true_and]
    change (evalUniv raw)[i] = decide ((evalUniv raw).getD i false = true)
    rw [List.getD_eq_getElem _ _ hi1]
    simp

theorem alg_correct {q n m : ℕ} [Fact q.Prime] (hq : 3 ≤ q)
    (hm : q ^ (q ^ 2) * (n + 1) ^ (q - 1) ≤ m) (h : Fin m → Fin n → ZMod q) :
    IsZeroSubsetSumQ h (alg q n m h) := by
  by_cases hn0 : n = 0
  · subst hn0
    have hzero := evalUniv_n_zero hq hm h
    have halg : alg q 0 m h = {⟨0, by
        have hpos : 0 < q ^ (q ^ 2) * (0 + 1) ^ (q - 1) :=
          Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
        omega⟩} := by
      ext i
      simp only [alg, hzero, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      unfold encodeSubset
      rw [List.getD_eq_getElem _ _ (by simp [i.2]), List.getElem_map, List.getElem_finRange]
      simp [Fin.ext_iff]
    rw [halg]
    refine ⟨Finset.singleton_nonempty _, ?_⟩
    funext j
    exact j.elim0
  · have hn : 1 ≤ n := by omega
    have hval := evalUniv_valid_true hq hn hm h
    rcases hval.1 with ⟨_, _, hm', _, _⟩
    set raw := unaryD q ++ encodeSubsetSumInstance h
    have hlen_inst : q + n + m + 3 ≤ raw.length := length_inst_ge h
    have hmL : m < raw.length := by omega
    have hmRange : (List.range raw.length).take m = List.range m := by
      rw [List.take_range, min_eq_left hmL.le]
    let sel := readout (List.range raw.length) ((List.range raw.length).take ((parseNums raw).getD 0 0))
      ((parseNums raw).getD 0 0)
      (((List.range raw.length).take ((parseNums raw).getD 0 0)).drop 1 |>.foldl
        (fun acc _ => mulCap ((parseNums raw).getD 2 0 + 1) acc ((parseNums raw).getD 0 0)) 1)
      ((levelLoop (List.range raw.length) ((List.range raw.length).take ((parseNums raw).getD 0 0))
        ((List.range raw.length).take ((parseNums raw).getD 1 0))
        ((parseNums raw).getD 0 0) ((parseNums raw).getD 1 0) ((parseNums raw).getD 2 0)
        ((List.range raw.length).take (((((List.range raw.length).take ((parseNums raw).getD 0 0)).drop 1).foldl
          (fun acc _ => (mulCap ((parseNums raw).getD 2 0 + 1) acc.1
            (mulCap ((parseNums raw).getD 2 0 + 1) acc.2 ((parseNums raw).getD 1 0 + 1)),
            mulCap ((parseNums raw).getD 2 0 + 1) acc.2 ((parseNums raw).getD 0 0 - 1))) (1, 1)).1)
          |>.map (fun i => [(((List.range raw.length).take ((parseNums raw).getD 2 0) |>.map
            (fun r => ((parseNums raw).drop 3 |>.drop (r * (parseNums raw).getD 1 0)).take
              ((parseNums raw).getD 1 0))).getD i [], [i])]))).getD 0 [])
    have hif : evalUniv raw = ((List.range raw.length).take ((parseNums raw).getD 2 0)).map
        (fun i => sel.any (fun x => x == i)) := by
      unfold evalUniv
      dsimp only
      rw [hval.2, Bool.not_true, if_neg Bool.false_ne_true]
    have heval : evalUniv raw = (List.range m).map (fun i => sel.any (fun x => x == i)) := by
      rw [hif, hm', hmRange]
    have hprops := readout_props hq hn hm h
    rcases hprops with ⟨_, hlt_m, hne_sel, hsum0⟩
    have halg_mem : ∀ i : Fin m, i ∈ alg q n m h ↔ i.1 ∈ sel := by
      intro i
      simp only [alg, Finset.mem_filter, Finset.mem_univ, true_and]
      change (evalUniv raw).getD i.1 false = true ↔ i.1 ∈ sel
      rw [heval, List.getD_eq_getElem _ _ (by simp [i.2]), List.getElem_map, List.getElem_range]
      rw [List.any_eq_true]
      exact ⟨fun ⟨x, hx, hxi⟩ => (beq_iff_eq.1 hxi) ▸ hx, fun hi => ⟨i.1, hi, beq_iff_eq.2 rfl⟩⟩
    refine ⟨?_, ?_⟩
    · obtain ⟨i0, hi0⟩ := List.exists_mem_of_ne_nil _ hne_sel
      exact ⟨⟨i0, hlt_m i0 hi0⟩, (halg_mem ⟨i0, hlt_m i0 hi0⟩).2 hi0⟩
    · funext j
      rw [Finset.sum_apply]
      have hbij : ∑ i ∈ alg q n m h, h i j =
          ∑ i ∈ sel.toFinset, (if hi : i < m then h ⟨i, hi⟩ j else 0) := by
        refine Finset.sum_bij (fun i _ => i.1) ?_ ?_ ?_ ?_
        · intro i hi
          rw [List.mem_toFinset]
          exact (halg_mem i).1 hi
        · intro i₁ _ i₂ _ heq; exact Fin.ext heq
        · intro i hi
          rw [List.mem_toFinset] at hi
          exact ⟨⟨i, hlt_m i hi⟩, (halg_mem ⟨i, hlt_m i hi⟩).2 hi, rfl⟩
        · intro i _; simp [i.2]
      rw [hbij]
      exact hsum0 j

end Readout

/-! ## Poly Automation, Size Bounds, and `Poly evalUniv` -/

section PolySection

open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic Polynomial

section FoldAndArith
variable {α β γ : Type} [Coding α] [Coding β] [Coding γ]

omit [Coding α] [Coding β] [Coding γ] in
theorem foldl_env (f : α → β → γ → β) (x : α) (l : List γ) (b : β) :
    l.foldl (fun (p : α × β) a => (p.1, f p.1 p.2 a)) (x, b) = (x, l.foldl (f x) b) := by
  induction l generalizing b with
  | nil => rfl
  | cons a l ih => exact ih _

theorem fold_size (f : α → β → γ → β) (G : Polynomial ℕ)
    (hG : ∀ x b a, (enc (f x b a)).length ≤ (enc b).length + G.eval ((enc x).length + (enc a).length))
    (x : α) (M : ℕ) (pre : List γ) (hpre : ∀ a ∈ pre, (enc a).length ≤ M) (acc : β) :
    (enc (pre.foldl (f x) acc)).length ≤ (enc acc).length + pre.length * G.eval ((enc x).length + M) := by
  induction pre generalizing acc with
  | nil => simp
  | cons a pre ih =>
    simp only [List.foldl_cons, List.length_cons]
    have h1 := ih (fun a' ha' => hpre a' (List.mem_cons_of_mem _ ha')) (f x acc a)
    have h2 := hG x acc a
    have h3 := polynomial_eval_mono G (show (enc x).length + (enc a).length ≤ (enc x).length + M by
      have := hpre a (List.mem_cons_self); omega)
    nlinarith

theorem Poly.list_foldl [Inhabited γ] {f : α → β → γ → β} {as : α → List γ} {b0 : α → β}
    (hf : Poly (fun y : (α × β) × γ => f y.1.1 y.1.2 y.2)) (has : Poly as) (hb0 : Poly b0)
    (G : Polynomial ℕ)
    (hG : ∀ x b a, (enc (f x b a)).length ≤ (enc b).length + G.eval ((enc x).length + (enc a).length)) :
    Poly (fun x => (as x).foldl (f x) (b0 x)) := by
  have hop : Poly (fun y : (α × β) × γ => (y.1.1, f y.1.1 y.1.2 y.2)) :=
    Poly.pair (Poly.comp Poly.fst Poly.fst) hf
  let P : PolyProgram (encodePair (encodePair enc enc) enc) (encodePair enc enc)
      (fun y : (α × β) × γ => (y.1.1, f y.1.1 y.1.2 y.2)) := hop.program
  let FP := PolyProgram.listFold (ea := (enc : γ → List Bool))
    (eb := encodePair (enc : α → List Bool) (enc : β → List Bool))
    P default (X + X * G) (by
      intro as' b' pre suf hsplit
      obtain ⟨x, acc⟩ := b'
      rw [foldl_env]
      have hpre : ∀ a ∈ pre, (enc a).length ≤ (encodeList enc as').length := by
        intro a ha
        exact EncodedList.member_length _ as' a (by rw [hsplit]; exact List.mem_append_left _ ha)
      have hs := fold_size f G hG x _ pre hpre acc
      have hlen : pre.length ≤ (encodeList enc as').length := by
        have h1 := EncodedList.length_le (enc : γ → List Bool) as'
        have h2 : pre.length ≤ as'.length := by rw [hsplit, List.length_append]; omega
        omega
      simp only [encodePair_length, eval_add, eval_X, eval_mul]
      set L := 2 * (encodeList enc as').length + 1 + (2 * (enc x).length + 1 + (enc acc).length)
      have hG' := polynomial_eval_mono G (show (enc x).length + (encodeList enc as').length ≤ L by omega)
      have hm : pre.length * G.eval ((enc x).length + (encodeList enc as').length) ≤ L * G.eval L :=
        Nat.mul_le_mul (by omega) hG'
      change 2 * (enc x).length + 1 + (enc (pre.foldl (f x) acc)).length ≤ L + L * G.eval L
      omega)
  have hFP : Poly (fun z : List γ × (α × β) =>
      z.1.foldl (fun b a => (fun y : (α × β) × γ => (y.1.1, f y.1.1 y.1.2 y.2)) (b, a)) z.2) := ⟨FP⟩
  have hin : Poly (fun x => (as x, (x, b0 x))) := by fun_prop
  have h := Poly.comp Poly.snd (Poly.comp hFP hin)
  simp only [foldl_env] at h
  exact h

theorem fold_size_max (f : α → β → γ → β) (G : Polynomial ℕ)
    (hG : ∀ x b a, (enc (f x b a)).length ≤ max (enc b).length (G.eval ((enc x).length + (enc a).length)))
    (x : α) (M : ℕ) (pre : List γ) (hpre : ∀ a ∈ pre, (enc a).length ≤ M) (acc : β) :
    (enc (pre.foldl (f x) acc)).length ≤ max (enc acc).length (G.eval ((enc x).length + M)) := by
  induction pre generalizing acc with
  | nil => simp
  | cons a pre ih =>
    simp only [List.foldl_cons]
    have h1 := ih (fun a' ha' => hpre a' (List.mem_cons_of_mem _ ha')) (f x acc a)
    have h2 := hG x acc a
    have h3 := polynomial_eval_mono G (show (enc x).length + (enc a).length ≤ (enc x).length + M by
      have := hpre a (List.mem_cons_self); omega)
    omega

theorem Poly.list_foldl_max [Inhabited γ] {f : α → β → γ → β} {as : α → List γ} {b0 : α → β}
    (hf : Poly (fun y : (α × β) × γ => f y.1.1 y.1.2 y.2)) (has : Poly as) (hb0 : Poly b0)
    (G : Polynomial ℕ)
    (hG : ∀ x b a, (enc (f x b a)).length ≤ max (enc b).length (G.eval ((enc x).length + (enc a).length))) :
    Poly (fun x => (as x).foldl (f x) (b0 x)) := by
  have hop : Poly (fun y : (α × β) × γ => (y.1.1, f y.1.1 y.1.2 y.2)) :=
    Poly.pair (Poly.comp Poly.fst Poly.fst) hf
  let P : PolyProgram (encodePair (encodePair enc enc) enc) (encodePair enc enc)
      (fun y : (α × β) × γ => (y.1.1, f y.1.1 y.1.2 y.2)) := hop.program
  let FP := PolyProgram.listFold (ea := (enc : γ → List Bool))
    (eb := encodePair (enc : α → List Bool) (enc : β → List Bool))
    P default (X + G) (by
      intro as' b' pre suf hsplit
      obtain ⟨x, acc⟩ := b'
      rw [foldl_env]
      have hpre : ∀ a ∈ pre, (enc a).length ≤ (encodeList enc as').length := by
        intro a ha
        exact EncodedList.member_length _ as' a (by rw [hsplit]; exact List.mem_append_left _ ha)
      have hs := fold_size_max f G hG x _ pre hpre acc
      simp only [encodePair_length, eval_add, eval_X]
      set L := 2 * (encodeList enc as').length + 1 + (2 * (enc x).length + 1 + (enc acc).length)
      have hG' := polynomial_eval_mono G (show (enc x).length + (encodeList enc as').length ≤ L by omega)
      change 2 * (enc x).length + 1 + (enc (pre.foldl (f x) acc)).length ≤ L + G.eval L
      omega)
  have hFP : Poly (fun z : List γ × (α × β) =>
      z.1.foldl (fun b a => (fun y : (α × β) × γ => (y.1.1, f y.1.1 y.1.2 y.2)) (b, a)) z.2) := ⟨FP⟩
  have hin : Poly (fun x => (as x, (x, b0 x))) := by fun_prop
  have h := Poly.comp Poly.snd (Poly.comp hFP hin)
  simp only [foldl_env] at h
  exact h

end FoldAndArith

section Arith
variable {α β : Type} [Coding α] [Coding β]

@[fun_prop] theorem Poly.nat_mod : Poly (fun x : ℕ × ℕ => x.1 % x.2) := ⟨PolyProgram.natMod⟩
@[fun_prop] theorem Poly.nat_div : Poly (fun x : ℕ × ℕ => x.1 / x.2) := ⟨PolyProgram.natDiv⟩
@[fun_prop] theorem Poly.nat_mod_comp {f g : α → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => f x % g x) := Poly.comp Poly.nat_mod (Poly.pair hf hg)
@[fun_prop] theorem Poly.nat_div_comp {f g : α → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => f x / g x) := Poly.comp Poly.nat_div (Poly.pair hf hg)
@[fun_prop] theorem Poly.nat_add_comp {f g : α → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => f x + g x) := Poly.comp Poly.nat_add (Poly.pair hf hg)
@[fun_prop] theorem Poly.nat_mul_comp {f g : α → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => f x * g x) := Poly.comp Poly.nat_mul (Poly.pair hf hg)
@[fun_prop] theorem Poly.nat_sub_comp {f g : α → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => f x - g x) := Poly.comp Poly.nat_sub (Poly.pair hf hg)
@[fun_prop] theorem Poly.bool_and_comp {f g : α → Bool} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => f x && g x) := Poly.comp Poly.bool_and (Poly.pair hf hg)
@[fun_prop] theorem Poly.bool_or_comp {f g : α → Bool} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => f x || g x) := Poly.comp Poly.bool_or (Poly.pair hf hg)
@[fun_prop] theorem Poly.bool_not_comp {f : α → Bool} (hf : Poly f) :
    Poly (fun x => !f x) := Poly.comp Poly.bool_not hf
@[fun_prop] theorem Poly.nat_beq_comp {f g : α → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => f x == g x) := by
  have h := Poly.nat_eq_comp hf hg
  have he : (fun x => decide (f x = g x)) = (fun x => f x == g x) := by
    funext x; cases h : (f x == g x) <;> simp_all
  rwa [he] at h

theorem list_all_eq_findIdx {γ : Type} (l : List γ) (p : γ → Bool) :
    l.all p = (l.findIdx (fun b => !p b) == l.length) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.all_cons, List.findIdx_cons, List.length_cons]
    cases h : p a <;> simp [ih]

@[fun_prop] theorem Poly.list_all [Inhabited β] {p : α → β → Bool} {as : α → List β}
    (hp : Poly (fun x : α × β => p x.1 x.2)) (ha : Poly as) : Poly (fun x => (as x).all (p x)) := by
  have h : Poly (fun x => ((as x).findIdx (fun b => !p x b) == (as x).length)) := by fun_prop
  simpa only [← list_all_eq_findIdx] using h

theorem list_any_eq_all {γ : Type} (l : List γ) (p : γ → Bool) :
    l.any p = !(l.all (fun b => !p b)) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.any_cons, List.all_cons, Bool.not_and, Bool.not_not, ih]

@[fun_prop] theorem Poly.list_any [Inhabited β] {p : α → β → Bool} {as : α → List β}
    (hp : Poly (fun x : α × β => p x.1 x.2)) (ha : Poly as) : Poly (fun x => (as x).any (p x)) := by
  have h : Poly (fun x => !((as x).all (fun b => !p x b))) := by fun_prop
  simpa only [← list_any_eq_all] using h

@[fun_prop] theorem Poly.list_take [Inhabited β] : Poly (fun x : List β × ℕ => x.1.take x.2) :=
  ⟨PolyProgram.listTake enc default⟩
@[fun_prop] theorem Poly.list_drop [Inhabited β] : Poly (fun x : List β × ℕ => x.1.drop x.2) :=
  ⟨PolyProgram.listDrop enc default⟩
@[fun_prop] theorem Poly.list_take_comp [Inhabited β] {l : α → List β} {k : α → ℕ} (hl : Poly l) (hk : Poly k) :
    Poly (fun x => (l x).take (k x)) := Poly.comp Poly.list_take (Poly.pair hl hk)
@[fun_prop] theorem Poly.list_drop_comp [Inhabited β] {l : α → List β} {k : α → ℕ} (hl : Poly l) (hk : Poly k) :
    Poly (fun x => (l x).drop (k x)) := Poly.comp Poly.list_drop (Poly.pair hl hk)
@[fun_prop] theorem Poly.list_append_comp [Inhabited β] {l l' : α → List β} (hl : Poly l) (hl' : Poly l') :
    Poly (fun x => l x ++ l' x) := Poly.comp Poly.list_append (Poly.pair hl hl')
@[fun_prop] theorem Poly.list_length_comp [Inhabited β] {l : α → List β} (hl : Poly l) :
    Poly (fun x => (l x).length) := Poly.comp Poly.list_length hl
@[fun_prop] theorem Poly.list_zip_comp [Inhabited β] {γ : Type} [Coding γ] [Inhabited γ]
    {l : α → List β} {l' : α → List γ} (hl : Poly l) (hl' : Poly l') :
    Poly (fun x => (l x).zip (l' x)) := Poly.comp Poly.list_zip (Poly.pair hl hl')
@[fun_prop] theorem Poly.list_cons_comp {a : α → β} {l : α → List β} (ha : Poly a) (hl : Poly l) :
    Poly (fun x => a x :: l x) := Poly.comp Poly.list_cons (Poly.pair ha hl)

theorem getD_var {γ : Type} [Inhabited γ] (l : List γ) (i : ℕ) (d : γ) :
    l.getD i d = if i < l.length then l[i]?.getD default else d := by
  split_ifs with h
  · rw [List.getD_eq_getElem _ _ h, ← List.getD_eq_getElem?_getD, List.getD_eq_getElem _ _ h]
  · rw [List.getD_eq_default _ _ (by omega)]

@[fun_prop] theorem Poly.list_getD_var [Inhabited β] {l : α → List β} {i : α → ℕ} {d : α → β}
    (hl : Poly l) (hi : Poly i) (hd : Poly d) : Poly (fun x => (l x).getD (i x) (d x)) := by
  simp only [getD_var (l _) (i _) (d _)]
  fun_prop

@[fun_prop] theorem Poly.nat_min_comp {f g : α → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => min (f x) (g x)) := by
  have : (fun x => min (f x) (g x)) = (fun x => if f x ≤ g x then f x else g x) := by
    funext x; split_ifs with h <;> omega
  rw [this]; fun_prop

@[fun_prop] theorem Poly.nat_max_comp {f g : α → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => max (f x) (g x)) := by
  have : (fun x => max (f x) (g x)) = (fun x => if f x ≤ g x then g x else f x) := by
    funext x; split_ifs with h <;> omega
  rw [this]; fun_prop

end Arith

section Size

theorem enc_nat (a : ℕ) : (enc a).length = a.size := Nat.size_eq_bits_len a

theorem enc_bool (b : Bool) : (enc b).length = 1 := by
  cases b <;> rfl

theorem size_le_self (a : ℕ) : a.size ≤ a := Nat.size_le.2 Nat.lt_two_pow_self

theorem size_add (a b : ℕ) : (a + b).size ≤ a.size + b.size + 1 := by
  apply Nat.size_le.2
  have ha := Nat.lt_size_self a
  have hb := Nat.lt_size_self b
  have h1 : 2 ^ a.size ≤ 2 ^ (a.size + b.size) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : 2 ^ b.size ≤ 2 ^ (a.size + b.size) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [pow_succ]; omega

theorem enc_list_nat_le (l : List ℕ) (S : ℕ) (h : ∀ a ∈ l, a.size ≤ S) :
    (enc l).length ≤ l.length * (2 * S + 1) :=
  EncodedList.length_bound _ l S (fun a ha => by rw [enc_nat]; exact h a ha)

theorem length_le_enc {β : Type} [Coding β] (l : List β) : l.length ≤ (enc l).length :=
  EncodedList.length_le _ l

theorem enc_pair {α β : Type} [Coding α] [Coding β] (x : α × β) :
    (enc x).length = 2 * (enc x.1).length + 1 + (enc x.2).length := encodePair_length _ _ _

theorem enc_list_append {β : Type} [Coding β] (l l' : List β) :
    (enc (l ++ l')).length = (enc l).length + (enc l').length := by
  change (encodeList enc (l ++ l')).length = _
  rw [EncodedList.append, List.length_append]; rfl

theorem enc_list_cons {β : Type} [Coding β] (a : β) (l : List β) :
    (enc (a :: l)).length = 2 * (enc a).length + 1 + (enc l).length := EncodedList.cons_length _ _ _

theorem enc_list_sum_eq {β : Type} [Coding β] (l : List β) :
    (enc l).length = 2 * (l.map (fun x => (enc x).length)).sum + l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [enc_list_cons, ih, List.map_cons, List.sum_cons, List.length_cons]
    ring

theorem enc_mem_le {β : Type} [Coding β] (l : List β) (a : β) (h : a ∈ l) :
    (enc a).length ≤ (enc l).length := EncodedList.member_length _ l a h

theorem enc_list_nat_bound (l : List ℕ) (M : ℕ) (hl : l.length ≤ M) (ha : ∀ a ∈ l, a ≤ M) :
    (enc l).length ≤ M * (2 * M + 1) := by
  have h1 := enc_list_nat_le l M (fun a h => (size_le_self a).trans (ha a h))
  exact h1.trans (Nat.mul_le_mul_right _ hl)

theorem enc_list_nat_bound_q (l : List ℕ) (M q : ℕ) (hl : l.length ≤ M) (ha : ∀ a ∈ l, a ≤ q) :
    (enc l).length ≤ M * (2 * q.size + 1) := by
  have h1 := enc_list_nat_le l q.size (fun a h => Nat.size_le_size (ha a h))
  exact h1.trans (Nat.mul_le_mul_right _ hl)

end Size

section PolyUniv
variable {α : Type} [Coding α]

@[fun_prop] theorem Poly.parseNums_p : Poly parseNums := by
  unfold parseNums
  refine Poly.comp Poly.snd ?_
  refine Poly.list_foldl (f := fun (_ : List Bool) (acc : ℕ × List ℕ) (bit : Bool) => stepP acc bit)
    (as := fun w => w) (b0 := fun _ => (0, [])) (by unfold stepP; fun_prop) (by fun_prop) (by fun_prop)
    (Polynomial.C 5) (fun w acc bit => ?_)
  unfold stepP
  split_ifs
  · simp only [enc_pair, enc_nat, eval_C]
    have := size_add acc.1 1
    have : (1 : ℕ).size = 1 := rfl
    omega
  · simp only [enc_pair, enc_nat, enc_list_append, enc_list_cons, eval_C, Nat.size_zero]
    have : (enc ([] : List ℕ)).length = 0 := rfl
    omega

@[fun_prop] theorem Poly.mulCap_comp {c f g : α → ℕ} (hc : Poly c) (hf : Poly f) (hg : Poly g) :
    Poly (fun x => mulCap (c x) (f x) (g x)) := by unfold mulCap; fun_prop
@[fun_prop] theorem Poly.addq_comp {q f g : α → ℕ} (hq : Poly q) (hf : Poly f) (hg : Poly g) :
    Poly (fun x => addq (q x) (f x) (g x)) := by unfold addq; fun_prop
@[fun_prop] theorem Poly.mulq_comp {q f g : α → ℕ} (hq : Poly q) (hf : Poly f) (hg : Poly g) :
    Poly (fun x => mulq (q x) (f x) (g x)) := by unfold mulq; fun_prop
@[fun_prop] theorem Poly.negq_comp {q f : α → ℕ} (hq : Poly q) (hf : Poly f) :
    Poly (fun x => negq (q x) (f x)) := by unfold negq; fun_prop
@[fun_prop] theorem Poly.invq_comp {qR : α → List ℕ} {q f : α → ℕ} (hqR : Poly qR) (hq : Poly q) (hf : Poly f) :
    Poly (fun x => invq (qR x) (q x) (f x)) := by unfold invq; fun_prop
@[fun_prop] theorem Poly.axpy_comp {q c : α → ℕ} {x y : α → List ℕ} (hq : Poly q) (hc : Poly c)
    (hx : Poly x) (hy : Poly y) : Poly (fun a => axpy (q a) (c a) (x a) (y a)) := by
  unfold axpy; fun_prop
@[fun_prop] theorem Poly.smul_comp {q c : α → ℕ} {x : α → List ℕ} (hq : Poly q) (hc : Poly c) (hx : Poly x) :
    Poly (fun a => smul (q a) (c a) (x a)) := by unfold smul; fun_prop
@[fun_prop] theorem Poly.vadd_comp {q : α → ℕ} {x y : α → List ℕ} (hq : Poly q) (hx : Poly x) (hy : Poly y) :
    Poly (fun a => vadd (q a) (x a) (y a)) := by unfold vadd; fun_prop
@[fun_prop] theorem Poly.vzero_comp {nR : α → List ℕ} (hnR : Poly nR) :
    Poly (fun a => vzero (nR a)) := by unfold vzero; fun_prop
theorem pivotOf_eq (q : ℕ) (x : List ℕ) :
    pivotOf q x = x.findIdx (fun a => !(q == 0) && !(a % q == 0)) := by
  unfold pivotOf
  congr 1; funext a; cases (q == 0) <;> simp [bne]

@[fun_prop] theorem Poly.pivotOf_comp {q : α → ℕ} {x : α → List ℕ} (hq : Poly q) (hx : Poly x) :
    Poly (fun a => pivotOf (q a) (x a)) := by
  simp_rw [pivotOf_eq]
  fun_prop

theorem addq_le (q a b : ℕ) : addq q a b ≤ q := by
  unfold addq
  split_ifs with h
  · omega
  · have hq : 0 < q := by simp at h; omega
    exact (Nat.mod_lt _ hq).le

theorem mulq_le (q a b : ℕ) : mulq q a b ≤ q := by
  unfold mulq
  split_ifs with h
  · omega
  · have hq : 0 < q := by simp at h; omega
    exact (Nat.mod_lt _ hq).le

theorem axpy_le (q c : ℕ) (x y : List ℕ) : ∀ a ∈ axpy q c x y, a ≤ q := by
  intro a ha
  obtain ⟨p, _, rfl⟩ := List.mem_map.1 ha
  exact addq_le q _ _

theorem redStep_size (q : ℕ) (xw : List ℕ × List ℕ) (r : Row) :
    (enc (redStep q xw r)).length ≤ 3 * (2 * q.size + 1) * (enc r).length + 1 := by
  simp only [redStep]
  rw [enc_pair]
  have h1 := enc_list_nat_bound_q (axpy q (xw.1.getD r.1 0) xw.1 r.2.1) r.2.1.length q
    (by simp [axpy]) (axpy_le q _ _ _)
  have h2 := enc_list_nat_bound_q (axpy q (xw.1.getD r.1 0) xw.2 r.2.2) r.2.2.length q
    (by simp [axpy]) (axpy_le q _ _ _)
  have h5 := length_le_enc r.2.1
  have h6 := length_le_enc r.2.2
  have e1 : (enc r).length = 2 * (enc r.1).length + 1 + (2 * (enc r.2.1).length + 1 + (enc r.2.2).length) := by
    rw [enc_pair, enc_pair]
  have m1 : r.2.1.length * (2 * q.size + 1) ≤ (enc r).length * (2 * q.size + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  have m2 : r.2.2.length * (2 * q.size + 1) ≤ (enc r).length * (2 * q.size + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  nlinarith

theorem Poly.reduce_raw : Poly (fun p : (ℕ × List Row) × (List ℕ × List ℕ) => reduce p.1.1 p.1.2 p.2) := by
  unfold reduce
  have hstep : Poly (fun y : (((ℕ × List Row) × (List ℕ × List ℕ)) × (List ℕ × List ℕ)) × Row =>
      redStep y.1.1.1.1 y.1.2 y.2) := by
    unfold redStep; fun_prop
  refine Poly.list_foldl hstep (by fun_prop) (by fun_prop)
    (Polynomial.C 3 * (Polynomial.C 2 * X + 1) * X + 1) (fun x b r => ?_)
  have hs := redStep_size x.1.1 b r
  have hq : x.1.1.size ≤ (enc x).length := by
    rw [← enc_nat]; simp only [enc_pair]; omega
  have hr : (enc r).length ≤ (enc x).length + (enc r).length := by omega
  simp only [eval_add, eval_mul, eval_C, eval_X, eval_one]
  nlinarith

@[fun_prop] theorem Poly.reduce_comp {qf : α → ℕ} {Bf : α → List Row} {xwf : α → List ℕ × List ℕ}
    (hq : Poly qf) (hB : Poly Bf) (hxw : Poly xwf) :
    Poly (fun a => reduce (qf a) (Bf a) (xwf a)) :=
  Poly.comp Poly.reduce_raw (Poly.pair (Poly.pair hq hB) hxw)

theorem okDep_size_bound (q e d : ℕ) (st : DepState) (hok : okDep q e d st = true) :
    (enc st).length ≤
      2 * (d * (2 * (2 * d.size + 1 + 2 * (d * (2 * q.size + 1)) + 1 + e * (2 * q.size + 1)) + 1) + d) + 4 +
      e * (2 * q.size + 1) := by
  unfold okDep at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
  rcases hok with ⟨⟨⟨h1len, h1all⟩, h2len⟩, h2all⟩
  have hrow_le : ∀ row ∈ st.1,
      (enc row).length ≤ 2 * d.size + 1 + 2 * (d * (2 * q.size + 1)) + 1 + e * (2 * q.size + 1) := by
    intro row hrow
    obtain ⟨⟨⟨⟨hr1, hr21⟩, hr22⟩, ha1⟩, ha2⟩ := h1all row hrow
    have h1 := enc_list_nat_bound_q row.2.1 d q hr21 ha1
    have h2 := enc_list_nat_bound_q row.2.2 e q hr22 ha2
    have hr1s : (enc row.1).length ≤ d.size := by rw [enc_nat]; exact Nat.size_le_size hr1
    simp only [enc_pair]
    omega
  have hst1 : (enc st.1).length ≤
      2 * (d * (2 * d.size + 1 + 2 * (d * (2 * q.size + 1)) + 1 + e * (2 * q.size + 1))) + d := by
    rw [enc_list_sum_eq]
    have hsum : (st.1.map (fun x => (enc x).length)).sum ≤
        st.1.length * (2 * d.size + 1 + 2 * (d * (2 * q.size + 1)) + 1 + e * (2 * q.size + 1)) := by
      have : ∀ x ∈ st.1.map (fun r => (enc r).length),
          x ≤ 2 * d.size + 1 + 2 * (d * (2 * q.size + 1)) + 1 + e * (2 * q.size + 1) := by
        intro x hx; obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx; exact hrow_le r hr
      calc (st.1.map (fun r => (enc r).length)).sum
          ≤ (st.1.map (fun r => (enc r).length)).length *
            (2 * d.size + 1 + 2 * (d * (2 * q.size + 1)) + 1 + e * (2 * q.size + 1)) :=
              List.sum_le_card_nsmul _ _ (fun x hx => this x hx)
        _ = st.1.length * _ := by simp
    have hm1 := Nat.mul_le_mul_right
      (2 * d.size + 1 + 2 * (d * (2 * q.size + 1)) + 1 + e * (2 * q.size + 1)) h1len
    omega
  have hst22 : (enc st.2.2).length ≤ e * (2 * q.size + 1) :=
    enc_list_nat_bound_q st.2.2 e q h2len h2all
  have hb : (enc st.2.1).length = 1 := enc_bool st.2.1
  have hmul : 2 * (d * (2 * d.size + 1 + 2 * (d * (2 * q.size + 1)) + 1 + e * (2 * q.size + 1))) + d ≤
      d * (2 * (2 * d.size + 1 + 2 * (d * (2 * q.size + 1)) + 1 + e * (2 * q.size + 1)) + 1) :=
    le_of_eq (by ring)
  rw [enc_pair, enc_pair, hb]
  omega

theorem okDep_ite_size_bound (q e d : ℕ) (next : DepState) :
    (enc (if okDep q e d next then next else ([], false, []))).length ≤
      2 * (d * (2 * (2 * d.size + 1 + 2 * (d * (2 * q.size + 1)) + 1 + e * (2 * q.size + 1)) + 1) + d) + 4 +
      e * (2 * q.size + 1) := by
  by_cases hok : okDep q e d next = true
  · rw [if_pos hok]; exact okDep_size_bound q e d next hok
  · rw [if_neg hok]
    have hnil : (enc (([] : List Row), false, ([] : List ℕ))).length ≤ 4 := by
      simp only [enc_pair, enc_bool]
      have : (enc ([] : List Row)).length = 0 := rfl
      have : (enc ([] : List ℕ)).length = 0 := rfl
      omega
    omega

theorem Poly.findDep_raw :
    Poly (fun p : (List ℕ × List ℕ) × (ℕ × List (List ℕ)) => findDep p.1.1 p.1.2 p.2.1 p.2.2) := by
  unfold findDep
  have hfold : Poly (fun p : (List ℕ × List ℕ) × (ℕ × List (List ℕ)) =>
      (p.1.1.take p.2.2.length).foldl
        (depStep (p.1.1.take p.2.2.length) p.1.2 p.2.1 (p.2.2.getD 0 []).length p.2.2)
        ([], false, [])) := by
    have hstep : Poly (fun y : (((List ℕ × List ℕ) × (ℕ × List (List ℕ))) × DepState) × ℕ =>
        depStep (y.1.1.1.1.take y.1.1.2.2.length) y.1.1.1.2 y.1.1.2.1
          (y.1.1.2.2.getD 0 []).length y.1.1.2.2 y.1.2 y.2) := by
      unfold depStep okDep
      fun_prop
    let G : Polynomial ℕ :=
      C 2 * (X * (C 2 * (C 2 * X + 1 + C 2 * (X * (C 2 * X + 1)) + 1 + X * (C 2 * X + 1)) + 1) + X) + C 4 +
      X * (C 2 * X + 1) + C 20
    refine Poly.list_foldl_max hstep (by fun_prop) (by fun_prop) G (fun x b k => ?_)
    set e := x.2.2.length
    set d := (x.2.2.getD 0 []).length
    set q := x.2.1
    have he_le : e ≤ (enc x).length := by
      have h1 := length_le_enc x.2.2
      have h2 : (enc x.2.2).length ≤ (enc x).length := by rw [enc_pair x, enc_pair x.2]; omega
      omega
    have hd_le : d ≤ (enc x).length := by
      cases hw : x.2.2 with
      | nil => simp [d, hw]
      | cons w ws =>
        have h1 := length_le_enc w
        have h2 : (enc w).length ≤ (enc (w :: ws)).length := by simp only [enc_list_cons]; omega
        rw [← hw] at h2
        have h3 : (enc x.2.2).length ≤ (enc x).length := by rw [enc_pair x, enc_pair x.2]; omega
        dsimp [d]; rw [hw]; simp only [List.getD_cons_zero]; omega
    have hq_le : q.size ≤ (enc x).length := by
      rw [← enc_nat]; dsimp only [q]; rw [enc_pair x, enc_pair x.2]; omega
    have hds_le : d.size ≤ (enc x).length := (size_le_self d).trans hd_le
    dsimp only [depStep]
    have hbd := okDep_ite_size_bound q e d (if b.2.1 then b else
      let e_k := (x.1.1.take e).map (fun j => if j == k then 1 else 0)
      let W_k := x.2.2.getD k []
      let r := reduce q b.1 (W_k, e_k)
      let p := pivotOf q r.1
      if p < r.1.length then
        let c := invq x.1.2 q (r.1.getD p 0)
        (b.1 ++ [(p, smul q c r.1, smul q c r.2)], false, [])
      else ([], true, r.2))
    set S := (enc x).length + (enc k).length
    have h1 : d ≤ S := hd_le.trans (by omega)
    have h2 : e ≤ S := he_le.trans (by omega)
    have h3 : q.size ≤ S := hq_le.trans (by omega)
    have h4 : d.size ≤ S := hds_le.trans (by omega)
    simp only [G, eval_add, eval_mul, eval_C, eval_X, eval_one]
    have h5 : 2 * d.size + 1 + 2 * (d * (2 * q.size + 1)) + 1 + e * (2 * q.size + 1) ≤
        2 * S + 1 + 2 * (S * (2 * S + 1)) + 1 + S * (2 * S + 1) := by nlinarith
    have h6 : d * (2 * (2 * d.size + 1 + 2 * (d * (2 * q.size + 1)) + 1 + e * (2 * q.size + 1)) + 1) + d ≤
        S * (2 * (2 * S + 1 + 2 * (S * (2 * S + 1)) + 1 + S * (2 * S + 1)) + 1) + S := by
      calc d * (2 * (2 * d.size + 1 + 2 * (d * (2 * q.size + 1)) + 1 + e * (2 * q.size + 1)) + 1) + d
          ≤ S * (2 * (2 * d.size + 1 + 2 * (d * (2 * q.size + 1)) + 1 + e * (2 * q.size + 1)) + 1) + S := by
            have := Nat.mul_le_mul_right (2 * (2 * d.size + 1 + 2 * (d * (2 * q.size + 1)) + 1 + e * (2 * q.size + 1)) + 1) h1
            omega
        _ ≤ S * (2 * (2 * S + 1 + 2 * (S * (2 * S + 1)) + 1 + S * (2 * S + 1)) + 1) + S := by
            have := Nat.mul_le_mul_left S (by omega : 2 * (2 * d.size + 1 + 2 * (d * (2 * q.size + 1)) + 1 + e * (2 * q.size + 1)) + 1 ≤
              2 * (2 * S + 1 + 2 * (S * (2 * S + 1)) + 1 + S * (2 * S + 1)) + 1)
            omega
    have h7 : e * (2 * q.size + 1) ≤ S * (2 * S + 1) := Nat.mul_le_mul h2 (by omega)
    exact hbd.trans (by omega)
  exact Poly.comp Poly.snd (Poly.comp Poly.snd hfold)

theorem Poly.findDep_comp {aR qR : α → List ℕ} {qf : α → ℕ} {Wf : α → List (List ℕ)}
    (haR : Poly aR) (hqR : Poly qR) (hq : Poly qf) (hW : Poly Wf) :
    Poly (fun a => findDep (aR a) (qR a) (qf a) (Wf a)) := by
  have hg : Poly (fun a => ((aR a, qR a), (qf a, Wf a))) :=
    Poly.pair (Poly.pair haR hqR) (Poly.pair hq hW)
  exact Poly.comp (f := fun p : (List ℕ × List ℕ) × (ℕ × List (List ℕ)) => findDep p.1.1 p.1.2 p.2.1 p.2.2)
    (g := fun a => ((aR a, qR a), (qf a, Wf a))) Poly.findDep_raw hg

theorem Poly.vadd_fold_raw :
    Poly (fun p : (ℕ × List ℕ) × (List (List (List ℕ × List ℕ)) × (ℕ × List ℕ)) =>
      p.2.2.2.foldl (fun acc k => vadd p.1.1 acc ((p.2.1.getD k []).getD p.2.2.1 ([], [])).1) (vzero p.1.2)) := by
  have hstep : Poly (fun y : (((ℕ × List ℕ) × (List (List (List ℕ × List ℕ)) × (ℕ × List ℕ))) × List ℕ) × ℕ =>
      vadd y.1.1.1.1 y.1.2 ((y.1.1.2.1.getD y.2 []).getD y.1.1.2.2.1 ([], [])).1) := by fun_prop
  let G : Polynomial ℕ := X * (C 2 * X + 1)
  refine Poly.list_foldl_max hstep (by fun_prop) (by fun_prop) G (fun x b k => ?_)
  set vec := ((x.2.1.getD k []).getD x.2.2.1 ([], [])).1
  set q := x.1.1
  have hlen_le : (vadd q b vec).length ≤ vec.length := by simp [vadd]
  have hvec_le : vec.length ≤ (enc x).length := by
    by_cases hi : x.2.2.1 < (x.2.1.getD k []).length
    · have h1 := length_le_enc vec
      have h2 : (enc vec).length ≤ (enc ((x.2.1.getD k []).getD x.2.2.1 ([], []))).length := by
        dsimp only [vec]; rw [enc_pair]; omega
      have h3 : (enc ((x.2.1.getD k []).getD x.2.2.1 ([], []))).length ≤ (enc (x.2.1.getD k [])).length := by
        rw [List.getD_eq_getElem _ _ hi]
        exact enc_mem_le _ _ (List.getElem_mem hi)
      have h4 : (enc (x.2.1.getD k [])).length ≤ (enc x.2.1).length := by
        by_cases hk : k < x.2.1.length
        · rw [List.getD_eq_getElem _ _ hk]
          exact enc_mem_le _ _ (List.getElem_mem hk)
        · rw [List.getD_eq_default _ _ (by omega)]
          have : (enc ([] : Block)).length = 0 := rfl
          omega
      have h5 : (enc x.2.1).length ≤ (enc x).length := by rw [enc_pair x, enc_pair x.2]; omega
      omega
    · have hdef : (x.2.1.getD k []).getD x.2.2.1 ([], []) = ([], []) :=
        List.getD_eq_default _ _ (by omega)
      have hv0 : vec.length = 0 := by dsimp [vec]; rw [hdef]; rfl
      omega
  have hq_le : q.size ≤ (enc x).length := by
    rw [← enc_nat]; dsimp only [q]; rw [enc_pair x, enc_pair x.1]; omega
  have hbd := enc_list_nat_bound_q (vadd q b vec) vec.length q hlen_le (fun a ha => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 ha
    exact addq_le q _ _)
  set S := (enc x).length + (enc k).length
  have h6 : vec.length ≤ S := hvec_le.trans (by omega)
  have h7 : q.size ≤ S := hq_le.trans (by omega)
  have h8 : vec.length * (2 * q.size + 1) ≤ S * (2 * S + 1) := Nat.mul_le_mul h6 (by omega)
  simp only [G, eval_mul, eval_X, eval_add, eval_C, eval_one]
  omega

@[fun_prop] theorem Poly.vadd_fold_comp {qf : α → ℕ} {nRf : α → List ℕ}
    {cf : α → List Block} {idxf : α → ℕ} {ksf : α → List ℕ}
    (hq : Poly qf) (hnR : Poly nRf) (hc : Poly cf) (hidx : Poly idxf) (hks : Poly ksf) :
    Poly (fun a => (ksf a).foldl
      (fun acc k => vadd (qf a) acc (((cf a).getD k []).getD (idxf a) ([], [])).1)
      (vzero (nRf a))) :=
  Poly.comp Poly.vadd_fold_raw (Poly.pair (Poly.pair hq hnR) (Poly.pair hc (Poly.pair hidx hks)))

theorem list_sum_eq_foldl (l : List ℕ) : l.sum = l.foldl (· + ·) 0 := by
  have h : ∀ init, init + l.sum = l.foldl (· + ·) init := by
    induction l with
    | nil => intro init; simp
    | cons a l ih => intro init; rw [List.sum_cons, List.foldl_cons, ← add_assoc, ih]
  simpa using h 0

@[fun_prop] theorem Poly.list_sum_comp {l : α → List ℕ} (hl : Poly l) :
    Poly (fun x => (l x).sum) := by
  simp_rw [list_sum_eq_foldl]
  refine Poly.list_foldl (f := fun (_ : α) acc a => acc + a) (as := l) (b0 := fun _ => 0)
    (by fun_prop) hl (by fun_prop) (X + 1) (fun _ b a => ?_)
  have := size_add b a
  rw [enc_nat, enc_nat, enc_nat, eval_add, eval_X, eval_one]
  omega

theorem list_flatten_eq_foldl {β : Type} (l : List (List β)) :
    l.flatten = l.foldl (· ++ ·) [] := by
  have h : ∀ init : List β, init ++ l.flatten = l.foldl (· ++ ·) init := by
    induction l with
    | nil => intro init; simp
    | cons a l ih => intro init; rw [List.flatten_cons, List.foldl_cons, ← List.append_assoc]; exact ih (init ++ a)
  simpa using h []

@[fun_prop] theorem Poly.list_flatten_comp {β : Type} [Coding β] [Inhabited β]
    {l : α → List (List β)} (hl : Poly l) : Poly (fun x => (l x).flatten) := by
  simp_rw [list_flatten_eq_foldl]
  refine Poly.list_foldl (f := fun (_ : α) acc a => acc ++ a) (as := l) (b0 := fun _ => [])
    (by fun_prop) hl (by fun_prop) X (fun _ b a => ?_)
  rw [enc_list_append, eval_X]
  omega

theorem list_flatMap_eq {β γ : Type} (l : List β) (f : β → List γ) :
    l.flatMap f = (l.map f).flatten := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, List.flatten_cons, ih]

@[fun_prop] theorem Poly.list_flatMap_comp {β γ : Type} [Coding β] [Inhabited β]
    [Coding γ] [Inhabited γ] {l : α → List β} {f : α → β → List γ}
    (hl : Poly l) (hf : Poly (fun p : α × β => f p.1 p.2)) :
    Poly (fun x => (l x).flatMap (f x)) := by
  simp_rw [list_flatMap_eq]
  fun_prop

theorem Poly.buildChunk_inner_row_raw :
    Poly (fun p : (ℕ × List ℕ × List Block) × (List ℕ × ℕ) =>
      (p.2.1.foldl (fun acc k => vadd p.1.1 acc ((p.1.2.2.getD k []).getD p.2.2 ([], [])).1) (vzero p.1.2.1),
       p.2.1.flatMap (fun k => ((p.1.2.2.getD k []).getD p.2.2 ([], [])).2))) := by
  fun_prop

@[fun_prop] theorem Poly.buildChunk_inner_row_comp {β : Type} [Coding β]
    {qf : β → ℕ} {nRf : β → List ℕ} {cf : β → List Block} {ksf : β → List ℕ} {idxf : β → ℕ}
    (hq : Poly qf) (hnR : Poly nRf) (hc : Poly cf) (hks : Poly ksf) (hidx : Poly idxf) :
    Poly (fun b =>
      ((ksf b).foldl (fun acc k => vadd (qf b) acc (((cf b).getD k []).getD (idxf b) ([], [])).1) (vzero (nRf b)),
       (ksf b).flatMap (fun k => (((cf b).getD k []).getD (idxf b) ([], [])).2))) :=
  Poly.comp Poly.buildChunk_inner_row_raw (Poly.pair (Poly.pair hq (Poly.pair hnR hc)) (Poly.pair hks hidx))

theorem Poly.buildChunk_s_raw :
    Poly (fun p : (ℕ × List ℕ × List Block) × (List ℕ × List ℕ × List ℕ) × ℕ =>
      p.2.1.1.map (fun idx' =>
        ((p.2.1.2.1.filter (fun k => p.2.1.2.2.getD k 0 == p.2.2)).foldl
          (fun acc k => vadd p.1.1 acc ((p.1.2.2.getD k []).getD idx' ([], [])).1) (vzero p.1.2.1),
         (p.2.1.2.1.filter (fun k => p.2.1.2.2.getD k 0 == p.2.2)).flatMap
           (fun k => ((p.1.2.2.getD k []).getD idx' ([], [])).2)))) := by
  fun_prop

@[fun_prop] theorem Poly.buildChunk_s_comp {β : Type} [Coding β]
    {qf : β → ℕ} {nRf : β → List ℕ} {cf : β → List Block}
    {pIf eRf df : β → List ℕ} {sf : β → ℕ}
    (hq : Poly qf) (hnR : Poly nRf) (hc : Poly cf) (hpI : Poly pIf) (heR : Poly eRf)
    (hd : Poly df) (hs : Poly sf) :
    Poly (fun b =>
      (pIf b).map (fun idx' =>
        (((eRf b).filter (fun k => (df b).getD k 0 == sf b)).foldl
          (fun acc k => vadd (qf b) acc (((cf b).getD k []).getD idx' ([], [])).1) (vzero (nRf b)),
         ((eRf b).filter (fun k => (df b).getD k 0 == sf b)).flatMap
           (fun k => (((cf b).getD k []).getD idx' ([], [])).2)))) :=
  Poly.comp Poly.buildChunk_s_raw (Poly.pair (Poly.pair hq (Poly.pair hnR hc)) (Poly.pair (Poly.pair hpI (Poly.pair heR hd)) hs))

theorem Poly.buildChunk_mapW :
    Poly (fun ch : List Block => ch.map (fun b => b.flatMap Prod.fst)) := by
  have h1 : Poly (fun p : Block × (List ℕ × List ℕ) => p.2.1) := Poly.comp Poly.fst Poly.snd
  have h2 : Poly (fun b : Block => b.flatMap Prod.fst) := Poly.list_flatMap h1 Poly.identity
  exact Poly.list_map (Poly.comp h2 Poly.snd) Poly.identity

abbrev BCIn := (List ℕ × List ℕ × List ℕ) × (ℕ × ℕ × List Block) × (ℕ × ℕ)

theorem Poly.buildChunk_dep :
    Poly (fun p : BCIn =>
      findDep p.1.1 p.1.2.1 p.2.1.1 (((p.2.1.2.2.drop (p.2.1.2.1 * p.2.2.2)).take p.2.2.2).map (fun b => b.flatMap Prod.fst))) := by
  have hp1 : Poly (fun p : BCIn => p.1) := Poly.fst
  have hp2 : Poly (fun p : BCIn => p.2) := Poly.snd
  have haR := Poly.comp Poly.fst hp1
  have hqR := Poly.comp Poly.fst (Poly.comp Poly.snd hp1)
  have hp21 := Poly.comp Poly.fst hp2
  have hp22 := Poly.comp Poly.snd hp2
  have hq := Poly.comp Poly.fst hp21
  have hcb := Poly.comp Poly.snd hp21
  have hc := Poly.comp Poly.fst hcb
  have hb := Poly.comp Poly.snd hcb
  have hE := Poly.comp Poly.snd hp22
  have hchunk := Poly.list_take_comp (Poly.list_drop_comp hb (Poly.nat_mul_comp hc hE)) hE
  have hW := Poly.comp Poly.buildChunk_mapW hchunk
  exact Poly.findDep_comp haR hqR hq hW

theorem Poly.buildChunk_body :
    Poly (fun q : BCIn × ℕ =>
      (q.1.1.1.take q.1.2.2.1).map (fun idx' =>
        (((q.1.1.1.take q.1.2.2.2).filter (fun k =>
          (findDep q.1.1.1 q.1.1.2.1 q.1.2.1.1 (((q.1.2.1.2.2.drop (q.1.2.1.2.1 * q.1.2.2.2)).take q.1.2.2.2).map (fun b => b.flatMap Prod.fst))).getD k 0 == q.2)).foldl
            (fun acc k => vadd q.1.2.1.1 acc ((((q.1.2.1.2.2.drop (q.1.2.1.2.1 * q.1.2.2.2)).take q.1.2.2.2).getD k []).getD idx' ([], [])).1) (vzero q.1.1.2.2),
         ((q.1.1.1.take q.1.2.2.2).filter (fun k =>
          (findDep q.1.1.1 q.1.1.2.1 q.1.2.1.1 (((q.1.2.1.2.2.drop (q.1.2.1.2.1 * q.1.2.2.2)).take q.1.2.2.2).map (fun b => b.flatMap Prod.fst))).getD k 0 == q.2)).flatMap
            (fun k => ((((q.1.2.1.2.2.drop (q.1.2.1.2.1 * q.1.2.2.2)).take q.1.2.2.2).getD k []).getD idx' ([], [])).2)))) := by
  have hp1 : Poly (fun p : BCIn => p.1) := Poly.fst
  have hp2 : Poly (fun p : BCIn => p.2) := Poly.snd
  have haR := Poly.comp Poly.fst hp1
  have hqRnR := Poly.comp Poly.snd hp1
  have hnR := Poly.comp Poly.snd hqRnR
  have hp21 := Poly.comp Poly.fst hp2
  have hp22 := Poly.comp Poly.snd hp2
  have hq := Poly.comp Poly.fst hp21
  have hcb := Poly.comp Poly.snd hp21
  have hc := Poly.comp Poly.fst hcb
  have hb := Poly.comp Poly.snd hcb
  have hA := Poly.comp Poly.fst hp22
  have hE := Poly.comp Poly.snd hp22
  have hchunk := Poly.list_take_comp (Poly.list_drop_comp hb (Poly.nat_mul_comp hc hE)) hE
  have hqfst : Poly (fun q : BCIn × ℕ => q.1) := Poly.fst
  have hq' := Poly.comp hq hqfst
  have hnR' := Poly.comp hnR hqfst
  have hchunk' := Poly.comp hchunk hqfst
  have hpI := Poly.list_take_comp (Poly.comp haR hqfst) (Poly.comp hA hqfst)
  have heR := Poly.list_take_comp (Poly.comp haR hqfst) (Poly.comp hE hqfst)
  have hdep' := Poly.comp Poly.buildChunk_dep hqfst
  exact Poly.buildChunk_s_comp hq' hnR' hchunk' hpI heR hdep' Poly.snd

theorem Poly.buildChunk_raw :
    Poly (fun p : BCIn =>
      buildChunk p.1.1 p.1.2.1 p.1.2.2 p.2.1.1 0 p.2.1.2.2 p.2.2.1 p.2.2.2 p.2.1.2.1) := by
  have hp1 : Poly (fun p : BCIn => p.1) := Poly.fst
  have hqR : Poly (fun p : BCIn => p.1.2.1) := Poly.comp Poly.fst (Poly.comp Poly.snd hp1)
  have hl : Poly (fun p : BCIn => p.1.2.1.drop 1) :=
    Poly.list_drop_comp hqR (OAI.MetricKMedian.Binary.Automatic.Poly.const 1)
  have hfm := Poly.list_flatMap (f := fun (p : BCIn) (s : ℕ) =>
    (p.1.1.take p.2.2.1).map (fun idx' =>
      (((p.1.1.take p.2.2.2).filter (fun k =>
        (findDep p.1.1 p.1.2.1 p.2.1.1 (((p.2.1.2.2.drop (p.2.1.2.1 * p.2.2.2)).take p.2.2.2).map (fun b => b.flatMap Prod.fst))).getD k 0 == s)).foldl
          (fun acc k => vadd p.2.1.1 acc ((((p.2.1.2.2.drop (p.2.1.2.1 * p.2.2.2)).take p.2.2.2).getD k []).getD idx' ([], [])).1) (vzero p.1.2.2),
       ((p.1.1.take p.2.2.2).filter (fun k =>
        (findDep p.1.1 p.1.2.1 p.2.1.1 (((p.2.1.2.2.drop (p.2.1.2.1 * p.2.2.2)).take p.2.2.2).map (fun b => b.flatMap Prod.fst))).getD k 0 == s)).flatMap
          (fun k => ((((p.2.1.2.2.drop (p.2.1.2.1 * p.2.2.2)).take p.2.2.2).getD k []).getD idx' ([], [])).2)))) Poly.buildChunk_body hl
  have heq : (fun p : BCIn => buildChunk p.1.1 p.1.2.1 p.1.2.2 p.2.1.1 0 p.2.1.2.2 p.2.2.1 p.2.2.2 p.2.1.2.1) =
      (fun p : BCIn => (p.1.2.1.drop 1).flatMap (fun s =>
        (p.1.1.take p.2.2.1).map (fun idx' =>
          (((p.1.1.take p.2.2.2).filter (fun k =>
            (findDep p.1.1 p.1.2.1 p.2.1.1 (((p.2.1.2.2.drop (p.2.1.2.1 * p.2.2.2)).take p.2.2.2).map (fun b => b.flatMap Prod.fst))).getD k 0 == s)).foldl
              (fun acc k => vadd p.2.1.1 acc ((((p.2.1.2.2.drop (p.2.1.2.1 * p.2.2.2)).take p.2.2.2).getD k []).getD idx' ([], [])).1) (vzero p.1.2.2),
           ((p.1.1.take p.2.2.2).filter (fun k =>
            (findDep p.1.1 p.1.2.1 p.2.1.1 (((p.2.1.2.2.drop (p.2.1.2.1 * p.2.2.2)).take p.2.2.2).map (fun b => b.flatMap Prod.fst))).getD k 0 == s)).flatMap
              (fun k => ((((p.2.1.2.2.drop (p.2.1.2.1 * p.2.2.2)).take p.2.2.2).getD k []).getD idx' ([], [])).2))))) := by
    funext p; rfl
  rw [heq]
  exact hfm

@[fun_prop] theorem Poly.buildChunk_comp {aR qR nR : α → List ℕ} {qf nf : α → ℕ}
    {bf : α → List Block} {Af Ef cf : α → ℕ}
    (haR : Poly aR) (hqR : Poly qR) (hnR : Poly nR) (hq : Poly qf) (_hn : Poly nf)
    (hb : Poly bf) (hA : Poly Af) (hE : Poly Ef) (hc : Poly cf) :
    Poly (fun a => buildChunk (aR a) (qR a) (nR a) (qf a) (nf a) (bf a) (Af a) (Ef a) (cf a)) := by
  have heq : (fun a => buildChunk (aR a) (qR a) (nR a) (qf a) (nf a) (bf a) (Af a) (Ef a) (cf a)) =
      (fun a => buildChunk (aR a) (qR a) (nR a) (qf a) 0 (bf a) (Af a) (Ef a) (cf a)) := by
    funext a; rfl
  rw [heq]
  have hg : Poly (fun a => ((aR a, (qR a, nR a)), ((qf a, (cf a, bf a)), (Af a, Ef a)))) :=
    Poly.pair (Poly.pair haR (Poly.pair hqR hnR)) (Poly.pair (Poly.pair hq (Poly.pair hc hb)) (Poly.pair hA hE))
  exact Poly.comp (f := fun p : (List ℕ × List ℕ × List ℕ) × (ℕ × ℕ × List Block) × (ℕ × ℕ) =>
    buildChunk p.1.1 p.1.2.1 p.1.2.2 p.2.1.1 0 p.2.1.2.2 p.2.2.1 p.2.2.2 p.2.1.2.1)
    (g := fun a => ((aR a, (qR a, nR a)), ((qf a, (cf a, bf a)), (Af a, Ef a))))
    Poly.buildChunk_raw hg

@[fun_prop] theorem Poly.levelStep_comp {aR qR nR : α → List ℕ} {qf nf mf : α → ℕ}
    {bf : α → List Block} {lf : α → ℕ}
    (haR : Poly aR) (hqR : Poly qR) (hnR : Poly nR) (hq : Poly qf) (hn : Poly nf) (hm : Poly mf)
    (hb : Poly bf) (_hl : Poly lf) :
    Poly (fun a => levelStep (aR a) (qR a) (nR a) (qf a) (nf a) (mf a) (bf a) (lf a)) := by
  unfold levelStep okBlocks
  dsimp only
  fun_prop

theorem sum_map_add_mul {β : Type} (l : List β) (c d : ℕ) (f : β → ℕ) :
    (l.map (fun x => c + f x * d)).sum = l.length * c + (l.map f).sum * d := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    ring

theorem sum_map_add_mul2 {β : Type} (l : List β) (c₁ c₂ : ℕ) (f₁ f₂ : β → ℕ) :
    (l.map (fun x => f₁ x * c₁ + f₂ x * c₂)).sum = (l.map f₁).sum * c₁ + (l.map f₂).sum * c₂ := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

theorem okBlocks_size_bound (L q n m : ℕ) (blocks : List Block)
    (hok : okBlocks L q n m blocks = true) :
    (enc blocks).length ≤
      2 * ((L * L) * (4 * L * (2 * L + 1) + 3) + L * (2 * (2 * L + 1))) + L := by
  unfold okBlocks at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
  rcases hok with ⟨⟨⟨⟨⟨⟨hqL, hnL⟩, hmL⟩, hblen⟩, hsumlen⟩, hsupplen⟩, hall⟩
  have he_le : ∀ b ∈ blocks, ∀ e ∈ b,
      (enc e).length ≤ (2 * (L * (2 * L + 1)) + 1) + e.2.length * (2 * L + 1) := by
    intro b hb e he
    obtain ⟨⟨he1l, he1a⟩, he2a⟩ := hall b hb e he
    have h1 : (enc e.1).length ≤ L * (2 * L + 1) :=
      enc_list_nat_bound e.1 L (he1l.trans hnL) (fun a ha => (he1a a ha).trans hqL)
    have h2 : (enc e.2).length ≤ e.2.length * (2 * L + 1) :=
      enc_list_nat_le e.2 L (fun i hi => (size_le_self i).trans ((he2a i hi).trans hmL))
    rw [enc_pair]
    omega
  have hb_le : ∀ b ∈ blocks,
      (enc b).length ≤ b.length * (4 * L * (2 * L + 1) + 3) +
        (b.map (fun e => e.2.length)).sum * (2 * (2 * L + 1)) := by
    intro b hb
    rw [enc_list_sum_eq]
    have he_le' : ∀ e ∈ b, (enc e).length ≤ (2 * (L * (2 * L + 1)) + 1) + e.2.length * (2 * L + 1) :=
      he_le b hb
    have hmap : (b.map (fun e => (enc e).length)).sum ≤
        (b.map (fun e => (2 * (L * (2 * L + 1)) + 1) + e.2.length * (2 * L + 1))).sum := by
      clear * - he_le'
      induction b with
      | nil => simp
      | cons e es ih =>
        simp only [List.map_cons, List.sum_cons]
        have h1 := he_le' e List.mem_cons_self
        have h2 := ih (fun e' he' => he_le' e' (List.mem_cons_of_mem _ he'))
        omega
    rw [sum_map_add_mul] at hmap
    have hmul : 2 * (b.length * (2 * (L * (2 * L + 1)) + 1) + (b.map (fun e => e.2.length)).sum * (2 * L + 1)) +
        b.length = b.length * (4 * L * (2 * L + 1) + 3) + (b.map (fun e => e.2.length)).sum * (2 * (2 * L + 1)) := by
      ring
    omega
  rw [enc_list_sum_eq]
  have hmapB : (blocks.map (fun b => (enc b).length)).sum ≤
      (blocks.map (fun b => b.length * (4 * L * (2 * L + 1) + 3) +
        (b.map (fun e => e.2.length)).sum * (2 * (2 * L + 1)))).sum := by
    clear * - hb_le
    induction blocks with
    | nil => simp
    | cons b bs ih =>
      simp only [List.map_cons, List.sum_cons]
      have h1 := hb_le b List.mem_cons_self
      have h2 := ih (fun b' hb' => hb_le b' (List.mem_cons_of_mem _ hb'))
      omega
  rw [sum_map_add_mul2] at hmapB
  have hflat : (blocks.map (fun b => (b.map (fun e => e.2.length)).sum)).sum =
      (blocks.flatMap (fun b => b.map (fun e => e.2.length))).sum := by
    clear * -
    induction blocks with
    | nil => simp
    | cons b bs ih => simp [List.flatMap_cons, List.sum_append, ih]
  rw [hflat] at hmapB
  have hqm : q * m ≤ L * L := Nat.mul_le_mul hqL hmL
  have hm1 : (blocks.map List.length).sum * (4 * L * (2 * L + 1) + 3) ≤
      (L * L) * (4 * L * (2 * L + 1) + 3) := Nat.mul_le_mul_right _ (hsumlen.trans hqm)
  have hm2 : (blocks.flatMap (fun b => b.map (fun e => e.2.length))).sum * (2 * (2 * L + 1)) ≤
      L * (2 * (2 * L + 1)) := Nat.mul_le_mul_right _ (hsupplen.trans hmL)
  omega

theorem okBlocks_ite_size_bound (L q n m : ℕ) (rawNext : List Block) :
    (enc (if okBlocks L q n m rawNext then rawNext else [])).length ≤
      2 * ((L * L) * (4 * L * (2 * L + 1) + 3) + L * (2 * (2 * L + 1))) + L := by
  by_cases hok : okBlocks L q n m rawNext = true
  · rw [if_pos hok]; exact okBlocks_size_bound L q n m rawNext hok
  · rw [if_neg hok]; have : (enc ([] : List Block)).length = 0 := rfl; omega

theorem levelStep_size_bound (aR qR nR : List ℕ) (q n m : ℕ) (blocks : List Block) (ℓ : ℕ) :
    (enc (levelStep aR qR nR q n m blocks ℓ)).length ≤
      2 * ((aR.length * aR.length) * (4 * aR.length * (2 * aR.length + 1) + 3) +
        aR.length * (2 * (2 * aR.length + 1))) + aR.length := by
  unfold levelStep
  exact okBlocks_ite_size_bound _ _ _ _ _

abbrev LLIn := ((List ℕ × List ℕ × List ℕ) × (ℕ × ℕ × ℕ)) × List Block

theorem Poly.levelLoop_step :
    Poly (fun y : (LLIn × List Block) × ℕ =>
      levelStep y.1.1.1.1.1 y.1.1.1.1.2.1 y.1.1.1.1.2.2 y.1.1.1.2.1 y.1.1.1.2.2.1 y.1.1.1.2.2.2 y.1.2 y.2) := by
  have hy1 : Poly (fun y : (LLIn × List Block) × ℕ => y.1) := Poly.fst
  have hx1 := Poly.comp Poly.fst hy1
  have hb := Poly.comp Poly.snd hy1
  have hl : Poly (fun y : (LLIn × List Block) × ℕ => y.2) := Poly.snd
  have hx11 := Poly.comp Poly.fst hx1
  have h11 := Poly.comp Poly.fst hx11
  have h12 := Poly.comp Poly.snd hx11
  have haR := Poly.comp Poly.fst h11
  have hqRnR := Poly.comp Poly.snd h11
  have hqR := Poly.comp Poly.fst hqRnR
  have hnR := Poly.comp Poly.snd hqRnR
  have hq := Poly.comp Poly.fst h12
  have hnm := Poly.comp Poly.snd h12
  have hn := Poly.comp Poly.fst hnm
  have hm := Poly.comp Poly.snd hnm
  exact Poly.levelStep_comp haR hqR hnR hq hn hm hb hl

theorem Poly.levelLoop_raw :
    Poly (fun p : LLIn =>
      levelLoop p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2) := by
  let G : Polynomial ℕ := C 2 * ((X * X) * (C 4 * X * (C 2 * X + 1) + C 3) + X * (C 2 * (C 2 * X + 1))) + X
  have hp1 : Poly (fun x : LLIn => x.1) := Poly.fst
  have hqR0 := Poly.comp Poly.fst (Poly.comp Poly.snd (Poly.comp Poly.fst hp1))
  have has : Poly (fun x : LLIn => x.1.1.2.1.drop 1) :=
    Poly.list_drop_comp hqR0 (OAI.MetricKMedian.Binary.Automatic.Poly.const 1)
  have hb0 : Poly (fun x : LLIn => x.2) := Poly.snd
  have hG : ∀ (x : LLIn) (b : List Block) (k : ℕ),
      (enc (levelStep x.1.1.1 x.1.1.2.1 x.1.1.2.2 x.1.2.1 x.1.2.2.1 x.1.2.2.2 b k)).length ≤
        max (enc b).length (G.eval ((enc x).length + (enc k).length)) := by
    intro x b k
    have hbd := levelStep_size_bound x.1.1.1 x.1.1.2.1 x.1.1.2.2 x.1.2.1 x.1.2.2.1 x.1.2.2.2 b k
    have hL : x.1.1.1.length ≤ (enc x).length := by
      have h1 := length_le_enc x.1.1.1
      have h2 : (enc x.1.1.1).length ≤ (enc x).length := by
        rw [enc_pair x, enc_pair x.1, enc_pair x.1.1]; omega
      omega
    set S := (enc x).length + (enc k).length
    have hLS : x.1.1.1.length ≤ S := hL.trans (by omega)
    simp only [G, eval_add, eval_mul, eval_C, eval_X, eval_one]
    have hm1 : x.1.1.1.length * x.1.1.1.length ≤ S * S := Nat.mul_le_mul hLS hLS
    have hm2 : 4 * x.1.1.1.length * (2 * x.1.1.1.length + 1) + 3 ≤ 4 * S * (2 * S + 1) + 3 := by
      have : 4 * x.1.1.1.length * (2 * x.1.1.1.length + 1) ≤ 4 * S * (2 * S + 1) :=
        Nat.mul_le_mul (by omega) (by omega)
      omega
    have hm3 : (x.1.1.1.length * x.1.1.1.length) * (4 * x.1.1.1.length * (2 * x.1.1.1.length + 1) + 3) ≤
        (S * S) * (4 * S * (2 * S + 1) + 3) := Nat.mul_le_mul hm1 hm2
    have hm4 : x.1.1.1.length * (2 * (2 * x.1.1.1.length + 1)) ≤ S * (2 * (2 * S + 1)) :=
      Nat.mul_le_mul hLS (by omega)
    exact hbd.trans (by omega)
  exact Poly.list_foldl_max
    (f := fun (x : LLIn) => levelStep x.1.1.1 x.1.1.2.1 x.1.1.2.2 x.1.2.1 x.1.2.2.1 x.1.2.2.2)
    (as := fun x : LLIn => x.1.1.2.1.drop 1) (b0 := fun x : LLIn => x.2)
    Poly.levelLoop_step has hb0 G hG

@[fun_prop] theorem Poly.levelLoop_comp {aR qR nR : α → List ℕ} {qf nf mf : α → ℕ} {b0 : α → List Block}
    (haR : Poly aR) (hqR : Poly qR) (hnR : Poly nR) (hq : Poly qf) (hn : Poly nf) (hm : Poly mf)
    (hb0 : Poly b0) :
    Poly (fun a => levelLoop (aR a) (qR a) (nR a) (qf a) (nf a) (mf a) (b0 a)) := by
  have hg : Poly (fun a => (((aR a, (qR a, nR a)), (qf a, (nf a, mf a))), b0 a)) :=
    Poly.pair (Poly.pair (Poly.pair haR (Poly.pair hqR hnR)) (Poly.pair hq (Poly.pair hn hm))) hb0
  exact Poly.comp (f := fun p : ((List ℕ × List ℕ × List ℕ) × (ℕ × ℕ × ℕ)) × List Block =>
    levelLoop p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2)
    (g := fun a => (((aR a, (qR a, nR a)), (qf a, (nf a, mf a))), b0 a))
    Poly.levelLoop_raw hg

theorem Poly.qPowersList_raw :
    Poly (fun p : List ℕ × (ℕ × ℕ) => qPowersList p.1 p.2.1 p.2.2) := by
  unfold qPowersList
  refine Poly.comp Poly.snd ?_
  refine Poly.list_foldl (f := fun (x : List ℕ × (ℕ × ℕ)) (acc : ℕ × List ℕ) (_ : ℕ) =>
    (min (acc.1 * x.2.1) (x.2.2 + 1), acc.2 ++ [acc.1]))
    (as := fun p => p.1.drop 1) (b0 := fun _ => (1, []))
    (by fun_prop) (by fun_prop) (by fun_prop) (C 2 * X + C 6) (fun x acc _ => ?_)
  have hm : (min (acc.1 * x.2.1) (x.2.2 + 1)).size ≤ (x.2.2 + 1).size :=
    Nat.size_le_size (min_le_right _ _)
  have hadd := size_add x.2.2 1
  have h1s : (1 : ℕ).size = 1 := rfl
  have hqp : x.2.2.size ≤ (enc x).length := by
    rw [← enc_nat, enc_pair x, enc_pair x.2]; omega
  have hcons : (enc [acc.1]).length = 2 * (enc acc.1).length + 1 := by
    rw [enc_list_cons]; have : (enc ([] : List ℕ)).length = 0 := rfl; omega
  rw [enc_pair acc, enc_pair (min (acc.1 * x.2.1) (x.2.2 + 1), acc.2 ++ [acc.1]),
    enc_list_append, hcons, enc_nat, enc_nat]
  simp only [eval_add, eval_mul, eval_C, eval_X]
  omega

@[fun_prop] theorem Poly.qPowersList_comp {qRf : α → List ℕ} {qf qPf : α → ℕ}
    (hqR : Poly qRf) (hq : Poly qf) (hqP : Poly qPf) :
    Poly (fun a => qPowersList (qRf a) (qf a) (qPf a)) :=
  Poly.comp (f := fun p : List ℕ × (ℕ × ℕ) => qPowersList p.1 p.2.1 p.2.2)
    Poly.qPowersList_raw (Poly.pair hqR (Poly.pair hq hqP))

@[fun_prop] theorem Poly.evalTreeAt_comp {qf : α → ℕ} {qPf : α → List ℕ} {tf : α → ℕ}
    (hq : Poly qf) (hqP : Poly qPf) (ht : Poly tf) :
    Poly (fun a => evalTreeAt (qf a) (qPf a) (tf a)) := by
  unfold evalTreeAt; fun_prop

theorem Poly.isRootedTreeBool_raw :
    Poly (fun p : List ℕ × List ℕ => isRootedTreeBool p.1 p.2) := by
  unfold isRootedTreeBool
  have hinner : Poly (fun p : (List ℕ × List ℕ) × ℕ =>
      (p.1.1.drop 1).foldl (fun x _ => if x == 0 then 0 else p.1.2.getD (x - 1) 0) p.2) := by
    refine Poly.list_foldl_max (f := fun (z : (List ℕ × List ℕ) × ℕ) (x : ℕ) (_ : ℕ) =>
      if x == 0 then 0 else z.1.2.getD (x - 1) 0)
      (as := fun z => z.1.1.drop 1) (b0 := fun z => z.2)
      (by fun_prop) (by fun_prop) (by fun_prop) X (fun z x _ => ?_)
    rw [eval_X]
    split_ifs
    · have : (enc (0 : ℕ)).length = 0 := rfl; rw [this]; omega
    · by_cases hi : x - 1 < z.1.2.length
      · have h1 : (enc (z.1.2.getD (x - 1) 0)).length ≤ (enc z.1.2).length := by
          rw [List.getD_eq_getElem _ _ hi]
          exact enc_mem_le _ _ (List.getElem_mem hi)
        have h2 : (enc z.1.2).length ≤ (enc z).length := by rw [enc_pair, enc_pair]; omega
        omega
      · rw [List.getD_eq_default _ _ (by omega)]
        have : (enc (0 : ℕ)).length = 0 := rfl; rw [this]; omega
  fun_prop

@[fun_prop] theorem Poly.isRootedTreeBool_comp {qRf Ef : α → List ℕ}
    (hqR : Poly qRf) (hE : Poly Ef) :
    Poly (fun a => isRootedTreeBool (qRf a) (Ef a)) :=
  Poly.comp Poly.isRootedTreeBool_raw (Poly.pair hqR hE)

theorem Poly.treeIdx_raw :
    Poly (fun p : (List ℕ × List ℕ) × (ℕ × ℕ) => treeIdx p.1.1 p.2.1 p.2.2 p.1.2) := by
  unfold treeIdx
  refine Poly.list_foldl_max (f := fun (z : (List ℕ × List ℕ) × (ℕ × ℕ)) (acc v : ℕ) =>
    let ev := z.1.2.getD (v - 1) 0
    let av := if z.2.1 == 0 then 0 else (v + (z.2.1 - ev % z.2.1)) % z.2.1
    min (acc * (z.2.1 - 1) + (av - 1)) z.2.2)
    (as := fun z => z.1.1.drop 1) (b0 := fun _ => 0)
    (by fun_prop) (by fun_prop) (by fun_prop) X (fun z acc v => ?_)
  have h1 : (min (acc * (z.2.1 - 1) + ((if z.2.1 == 0 then 0 else (v + (z.2.1 - z.1.2.getD (v - 1) 0 % z.2.1)) % z.2.1) - 1)) z.2.2).size ≤
      z.2.2.size := Nat.size_le_size (min_le_right _ _)
  have h2 : z.2.2.size ≤ (enc z).length := by
    rw [← enc_nat, enc_pair z, enc_pair z.2]; omega
  dsimp only; rw [enc_nat, eval_X]; omega

@[fun_prop] theorem Poly.treeIdx_comp {qRf : α → List ℕ} {qf bf : α → ℕ} {Ef : α → List ℕ}
    (hqR : Poly qRf) (hq : Poly qf) (hb : Poly bf) (hE : Poly Ef) :
    Poly (fun a => treeIdx (qRf a) (qf a) (bf a) (Ef a)) :=
  Poly.comp Poly.treeIdx_raw (Poly.pair (Poly.pair hqR hE) (Poly.pair hq hb))

@[fun_prop] theorem Poly.readout_comp {aR qR : α → List ℕ} {qf qPf : α → ℕ} {fbf : α → Block}
    (haR : Poly aR) (hqR : Poly qR) (hq : Poly qf) (hqP : Poly qPf) (hfb : Poly fbf) :
    Poly (fun a => readout (aR a) (qR a) (qf a) (qPf a) (fbf a)) := by
  unfold readout; fun_prop

theorem Poly.m_q1_raw :
    Poly (fun p : (ℕ × ℕ × ℕ) × List ℕ =>
      (p.2.foldl (fun acc _ =>
        (mulCap (p.1.1 + 1) acc.1 (mulCap (p.1.1 + 1) acc.2 (p.1.2.1 + 1)),
         mulCap (p.1.1 + 1) acc.2 (p.1.2.2 - 1))) (1, 1)).1) := by
  refine Poly.comp Poly.fst ?_
  refine Poly.list_foldl_max (f := fun (z : (ℕ × ℕ × ℕ) × List ℕ) (acc : ℕ × ℕ) (_ : ℕ) =>
    (mulCap (z.1.1 + 1) acc.1 (mulCap (z.1.1 + 1) acc.2 (z.1.2.1 + 1)),
     mulCap (z.1.1 + 1) acc.2 (z.1.2.2 - 1)))
    (as := fun z => z.2) (b0 := fun _ => (1, 1))
    (by unfold mulCap; fun_prop) (by fun_prop) (by fun_prop) (C 3 * X + C 7) (fun z acc _ => ?_)
  have h1 : (mulCap (z.1.1 + 1) acc.1 (mulCap (z.1.1 + 1) acc.2 (z.1.2.1 + 1))).size ≤ (z.1.1 + 1).size :=
    Nat.size_le_size (min_le_right _ _)
  have h2 : (mulCap (z.1.1 + 1) acc.2 (z.1.2.2 - 1)).size ≤ (z.1.1 + 1).size :=
    Nat.size_le_size (min_le_right _ _)
  have hadd := size_add z.1.1 1
  have h1s : (1 : ℕ).size = 1 := rfl
  have hm : z.1.1.size ≤ (enc z).length := by
    rw [← enc_nat, enc_pair z, enc_pair z.1]; omega
  rw [enc_pair acc,
    enc_pair (mulCap (z.1.1 + 1) acc.1 (mulCap (z.1.1 + 1) acc.2 (z.1.2.1 + 1)),
      mulCap (z.1.1 + 1) acc.2 (z.1.2.2 - 1)),
    enc_nat, enc_nat]
  simp only [eval_add, eval_mul, eval_C, eval_X]
  omega

@[fun_prop] theorem Poly.m_q1_comp {mf nf qf : α → ℕ} {qRf : α → List ℕ}
    (hm : Poly mf) (hn : Poly nf) (hq : Poly qf) (hqR : Poly qRf) :
    Poly (fun a => ((qRf a).foldl (fun acc _ =>
      (mulCap (mf a + 1) acc.1 (mulCap (mf a + 1) acc.2 (nf a + 1)),
       mulCap (mf a + 1) acc.2 (qf a - 1))) (1, 1)).1) :=
  Poly.comp (f := fun p : (ℕ × ℕ × ℕ) × List ℕ =>
    (p.2.foldl (fun acc _ =>
      (mulCap (p.1.1 + 1) acc.1 (mulCap (p.1.1 + 1) acc.2 (p.1.2.1 + 1)),
       mulCap (p.1.1 + 1) acc.2 (p.1.2.2 - 1))) (1, 1)).1)
    Poly.m_q1_raw (Poly.pair (Poly.pair hm (Poly.pair hn hq)) hqR)

theorem Poly.qPow_raw :
    Poly (fun p : (ℕ × ℕ) × List ℕ => p.2.foldl (fun acc _ => mulCap (p.1.1 + 1) acc p.1.2) 1) := by
  refine Poly.list_foldl_max (f := fun (z : (ℕ × ℕ) × List ℕ) acc _ => mulCap (z.1.1 + 1) acc z.1.2)
    (as := fun z => z.2) (b0 := fun _ => 1)
    (by unfold mulCap; fun_prop) (by fun_prop) (by fun_prop) (X + C 2) (fun z acc _ => ?_)
  have h1 : (mulCap (z.1.1 + 1) acc z.1.2).size ≤ (z.1.1 + 1).size :=
    Nat.size_le_size (min_le_right _ _)
  have hadd := size_add z.1.1 1
  have h1s : (1 : ℕ).size = 1 := rfl
  have hm : z.1.1.size ≤ (enc z).length := by
    rw [← enc_nat, enc_pair z, enc_pair z.1]; omega
  rw [enc_nat, eval_add, eval_X, eval_C]; omega

@[fun_prop] theorem Poly.qPow_comp {mf qf : α → ℕ} {qRf : α → List ℕ}
    (hm : Poly mf) (hq : Poly qf) (hqR : Poly qRf) :
    Poly (fun a => (qRf a).foldl (fun acc _ => mulCap (mf a + 1) acc (qf a)) 1) :=
  Poly.comp Poly.qPow_raw (Poly.pair (Poly.pair hm hq) hqR)

theorem Poly.evalUniv_p : Poly evalUniv := by
  have c0 : Poly (fun _ : List Bool => (0 : ℕ)) := OAI.MetricKMedian.Binary.Automatic.Poly.const 0
  have c1 : Poly (fun _ : List Bool => (1 : ℕ)) := OAI.MetricKMedian.Binary.Automatic.Poly.const 1
  have c2 : Poly (fun _ : List Bool => (2 : ℕ)) := OAI.MetricKMedian.Binary.Automatic.Poly.const 2
  have c3 : Poly (fun _ : List Bool => (3 : ℕ)) := OAI.MetricKMedian.Binary.Automatic.Poly.const 3
  have hL : Poly (fun raw : List Bool => raw.length) := Poly.list_length
  have hallR : Poly (fun raw : List Bool => List.range raw.length) := Poly.list_indices
  have hnums : Poly parseNums := Poly.parseNums_p
  have hq := Poly.list_getD_var hnums c0 c0
  have hn := Poly.list_getD_var hnums c1 c0
  have hm := Poly.list_getD_var hnums c2 c0
  have hqR := Poly.list_take_comp hallR hq
  have hnR := Poly.list_take_comp hallR hn
  have hmR := Poly.list_take_comp hallR hm
  have hm_q1 := Poly.m_q1_comp hm hn hq (Poly.list_drop_comp hqR c1)
  have hqPow := Poly.qPow_comp hm hq (Poly.list_drop_comp hqR c1)
  have list_map_u : ∀ {α β γ : Type} [Coding α] [Coding β] [Coding γ] [Inhabited β] [Inhabited γ]
      {g : α × β → γ} {as : α → List β},
      Poly g → Poly as → Poly (fun x => (as x).map (fun b => g (x, b))) :=
    fun hg ha => Poly.list_map hg ha
  have list_all_u : ∀ {α β : Type} [Coding α] [Coding β] [Inhabited β]
      {p : α × β → Bool} {as : α → List β},
      Poly p → Poly as → Poly (fun x => (as x).all (fun b => p (x, b))) :=
    fun hp ha => Poly.list_all hp ha
  have list_any_u : ∀ {α β : Type} [Coding α] [Coding β] [Inhabited β]
      {p : α × β → Bool} {as : α → List β},
      Poly p → Poly as → Poly (fun x => (as x).any (fun b => p (x, b))) :=
    fun hp ha => Poly.list_any hp ha
  have hH_ent := Poly.list_drop_comp (Poly.comp hnums (Poly.fst : Poly (fun p : List Bool × ℕ => p.1)))
    (OAI.MetricKMedian.Binary.Automatic.Poly.const 3)
  have hH_n := Poly.comp hn (Poly.fst : Poly (fun p : List Bool × ℕ => p.1))
  have hH_row := Poly.list_take_comp
    (Poly.list_drop_comp hH_ent (Poly.nat_mul_comp Poly.snd hH_n)) hH_n
  have hH := list_map_u hH_row hmR
  have hH_lt := Poly.nat_lt_comp (Poly.snd : Poly (fun p : (List Bool × List ℕ) × ℕ => p.2))
    (Poly.comp hq (Poly.comp (Poly.fst : Poly (fun p : List Bool × List ℕ => p.1))
      (Poly.fst : Poly (fun p : (List Bool × List ℕ) × ℕ => p.1))))
  have hH_rall := list_all_u hH_lt (Poly.snd : Poly (fun p : List Bool × List ℕ => p.2))
  have hH_all := list_all_u
    (Poly.bool_and_comp
      (Poly.nat_beq_comp (Poly.list_length_comp (Poly.snd : Poly (fun p : List Bool × List ℕ => p.2)))
        (Poly.comp hn (Poly.fst : Poly (fun p : List Bool × List ℕ => p.1))))
      hH_rall) hH
  have hv1 := Poly.nat_le_comp c3 hq
  have hv2 := Poly.nat_le_comp c1 hn
  have hv3 := Poly.nat_le_comp hm_q1 hm
  have hv4 := Poly.nat_le_comp hqPow hm
  have hv5 := Poly.nat_lt_comp hq hL
  have hv6 := Poly.nat_lt_comp hm hL
  have hv7 := Poly.nat_lt_comp hn hL
  have hv8 := Poly.nat_beq_comp (Poly.list_length_comp hH) hm
  have hvalid :=
    Poly.bool_and_comp hv1
      (Poly.bool_and_comp hv2
        (Poly.bool_and_comp hv3
          (Poly.bool_and_comp hv4
            (Poly.bool_and_comp hv5
              (Poly.bool_and_comp hv6
                (Poly.bool_and_comp hv7
                  (Poly.bool_and_comp hv8 hH_all)))))))
  have hcnd := Poly.bool_and_comp (Poly.nat_beq_comp hn c0)
    (Poly.bool_and_comp (Poly.nat_le_comp c1 hm) (Poly.nat_lt_comp hm hL))
  have hb1a := Poly.list_cons_comp (OAI.MetricKMedian.Binary.Automatic.Poly.const true)
    (list_map_u (OAI.MetricKMedian.Binary.Automatic.Poly.const false : Poly (fun _ : List Bool × ℕ => false))
      (Poly.list_drop_comp hmR c1))
  have hb1b := list_map_u
    (OAI.MetricKMedian.Binary.Automatic.Poly.const false : Poly (fun _ : List Bool × ℕ => false)) hmR
  have hbranch1 := Poly.ite hcnd hb1a hb1b
  have hblocks0_row := Poly.list_cons_comp
    (Poly.pair
      (Poly.list_getD_var (Poly.comp hH (Poly.fst : Poly (fun p : List Bool × ℕ => p.1)))
        (Poly.snd : Poly (fun p : List Bool × ℕ => p.2))
        (OAI.MetricKMedian.Binary.Automatic.Poly.const []))
      (Poly.list_cons_comp (Poly.snd : Poly (fun p : List Bool × ℕ => p.2))
        (OAI.MetricKMedian.Binary.Automatic.Poly.const [])))
    (OAI.MetricKMedian.Binary.Automatic.Poly.const [])
  have hblocks0 := list_map_u hblocks0_row (Poly.list_take_comp hallR hm_q1)
  have hfinal := Poly.levelLoop_comp hallR hqR hnR hq hn hm hblocks0
  have hfb := Poly.list_getD_var hfinal c0 (OAI.MetricKMedian.Binary.Automatic.Poly.const [])
  have hsel := Poly.readout_comp hallR hqR hq hqPow hfb
  have hsel_any := list_any_u
    (Poly.nat_beq_comp (Poly.snd : Poly (fun p : (List Bool × ℕ) × ℕ => p.2))
      (Poly.comp (Poly.snd : Poly (fun p : List Bool × ℕ => p.2))
        (Poly.fst : Poly (fun p : (List Bool × ℕ) × ℕ => p.1))))
    (Poly.comp hsel (Poly.fst : Poly (fun p : List Bool × ℕ => p.1)))
  have hbranch2 := list_map_u hsel_any hmR
  have hres := Poly.ite (Poly.bool_not_comp hvalid) hbranch1 hbranch2
  have hcongr : ∀ {f g : List Bool → List Bool}, (∀ raw, g raw = f raw) →
      Poly g → Poly f := by
    intro f g hfg hg; have : f = g := funext (fun x => (hfg x).symm); rwa [this]
  refine hcongr (fun raw => ?_) hres
  unfold evalUniv; dsimp only; simp only [Bool.and_assoc]

end PolyUniv

end PolySection

section RuntimeBound

open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic Polynomial
open F3SubsetSum F3SubsetSum.Supplement

def prependT (pre : List Bool) : Transducer where
  Q := Bool
  initial := true
  next q b := if q then (false, pre ++ [b]) else (false, [b])
  finish q := if q then pre else []

theorem prependT_run_false (pre w : List Bool) :
    (prependT pre).run false w = w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    simp only [Transducer.run, prependT, Bool.false_eq_true, ↓reduceIte, List.cons_append,
      List.nil_append]
    exact congrArg (b :: ·) ih

theorem prependT_run_true (pre w : List Bool) :
    (prependT pre).run (prependT pre).initial w = pre ++ w := by
  cases w with
  | nil => simp [Transducer.run, prependT]
  | cons b w =>
    calc (prependT pre).run (prependT pre).initial (b :: w)
        = (pre ++ [b]) ++ (prependT pre).run false w := rfl
      _ = (pre ++ [b]) ++ w := by rw [prependT_run_false]
      _ = pre ++ b :: w := by simp

def TMof (M : Machine) : Turing.TM2ComputableAux Bool Bool where
  tm := M.tm
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool

theorem outputsWithin_of_trace (M : Machine) (inp out : List Bool) {steps T : ℕ}
    (hT : Trace M.step steps (M.initialCfg inp) (M.finalCfg out)) (hle : steps ≤ T) :
    HMBinPacking.OutputsWithin (TMof M) inp out T := by
  have hev := hT.inTime
  refine ⟨⟨⟨hev.steps, ?_⟩, hev.steps_le_m.trans hle⟩⟩
  have hi : Turing.initList M.tm (List.map (⇑(TMof M).inputAlphabet.symm) inp) = M.initialCfg inp :=
    (congrArg (Turing.initList M.tm) (List.map_id inp)).trans (M.init_eq inp)
  have ho : Option.map (Turing.haltList M.tm) (some (List.map (⇑(TMof M).outputAlphabet.symm) out)) =
      some (M.finalCfg out) :=
    congrArg some ((congrArg (Turing.haltList M.tm) (List.map_id out)).trans (M.halt_eq out))
  exact (congrArg (fun x => (flip bind M.step)^[hev.steps] (some x)) hi).trans
    (hev.evals_in_steps.trans ho.symm)

theorem unaryD_length_eq (k : ℕ) : (unaryD k).length = k + 1 := by
  simp [unaryD, unary]

theorem list_flatMap_length_le {α β : Type*} (l : List α) (f : α → List β) (B : ℕ)
    (hf : ∀ x ∈ l, (f x).length ≤ B) : (l.flatMap f).length ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have hx := hf x List.mem_cons_self
    have hl := ih (fun y hy => hf y (List.mem_cons_of_mem _ hy))
    calc (f x).length + (l.flatMap f).length ≤ B + l.length * B := by omega
      _ = (l.length + 1) * B := by ring

theorem mid_length_le {q n m : ℕ} (hq : 3 ≤ q)
    (hm : q ^ (q ^ 2) * (n + 1) ^ (q - 1) ≤ m) (h : Fin m → Fin n → ZMod q) :
    (unaryD q ++ encodeSubsetSumInstance h).length ≤ 4 * (m + 1) ^ 3 := by
  have hq_pos : 0 < q := by omega
  have _ : NeZero q := ⟨hq_pos.ne'⟩
  have hq2_pos : 1 ≤ q ^ 2 := by nlinarith
  have hq1_pos : 1 ≤ q - 1 := by omega
  have hpow1 : q ≤ q ^ (q ^ 2) := Nat.le_self_pow (by omega) q
  have hpow2 : 1 ≤ (n + 1) ^ (q - 1) := Nat.one_le_pow _ _ (by omega)
  have hpow3 : 1 ≤ q ^ (q ^ 2) := Nat.one_le_pow _ _ hq_pos
  have hpow4 : n + 1 ≤ (n + 1) ^ (q - 1) := Nat.le_self_pow (by omega) (n + 1)
  have hqm : q ≤ m := calc
    q = q * 1 := (Nat.mul_one q).symm
    _ ≤ q ^ (q ^ 2) * (n + 1) ^ (q - 1) := Nat.mul_le_mul hpow1 hpow2
    _ ≤ m := hm
  have hnm : n + 1 ≤ m := calc
    n + 1 = 1 * (n + 1) := (Nat.one_mul (n + 1)).symm
    _ ≤ q ^ (q ^ 2) * (n + 1) ^ (q - 1) := Nat.mul_le_mul hpow3 hpow4
    _ ≤ m := hm
  have hrow : ∀ i : Fin m, ((List.finRange n).flatMap (fun j => unaryD (h i j).val)).length ≤ n * q := by
    intro i
    have h1 := list_flatMap_length_le (List.finRange n) (fun j => unaryD (h i j).val) q (fun j _ => by
      rw [unaryD_length_eq]
      exact ZMod.val_lt (h i j))
    simpa using h1
  have hmat : ((List.finRange m).flatMap (fun i =>
      (List.finRange n).flatMap (fun j => unaryD (h i j).val))).length ≤ m * (n * q) := by
    have h1 := list_flatMap_length_le (List.finRange m)
      (fun i => (List.finRange n).flatMap (fun j => unaryD (h i j).val)) (n * q) (fun i _ => hrow i)
    simpa using h1
  have hlen : (unaryD q ++ encodeSubsetSumInstance h).length ≤ (q + 1) + (n + 1) + (m + 1) + m * (n * q) := by
    unfold encodeSubsetSumInstance
    simp only [List.length_append, unaryD_length_eq]
    omega
  have hmnq : m * (n * q) ≤ (m + 1) ^ 3 := by
    have h1 : n * q ≤ (m + 1) * (m + 1) := Nat.mul_le_mul (by omega) (by omega)
    calc m * (n * q) ≤ (m + 1) * ((m + 1) * (m + 1)) := Nat.mul_le_mul (by omega) h1
      _ = (m + 1) ^ 3 := by ring
  have hm3 : m + 1 ≤ (m + 1) ^ 3 := by
    have h1 : 1 ≤ (m + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
    calc m + 1 = (m + 1) * 1 := (Nat.mul_one _).symm
      _ ≤ (m + 1) * (m + 1) ^ 2 := Nat.mul_le_mul_left _ h1
      _ = (m + 1) ^ 3 := by ring
  calc (unaryD q ++ encodeSubsetSumInstance h).length
      ≤ (q + 1) + (n + 1) + (m + 1) + m * (n * q) := hlen
    _ ≤ (m + 1) + (m + 1) + (m + 1) + (m + 1) ^ 3 := by omega
    _ ≤ (m + 1) ^ 3 + (m + 1) ^ 3 + (m + 1) ^ 3 + (m + 1) ^ 3 := by omega
    _ = 4 * (m + 1) ^ 3 := by ring

theorem poly_eval_nat_bound (P : Polynomial ℕ) :
    ∃ C k : ℕ, 0 < C ∧ ∀ x : ℕ, P.eval x ≤ C * (x + 1) ^ k := by
  refine ⟨P.sum (fun _ c => c) + 1, P.natDegree, Nat.succ_pos _, fun x => ?_⟩
  rw [Polynomial.eval_eq_sum]
  calc P.sum (fun i c => c * x ^ i)
      ≤ P.sum (fun _ c => c * (x + 1) ^ P.natDegree) := by
        unfold Polynomial.sum
        refine Finset.sum_le_sum fun i hi => ?_
        have hid : i ≤ P.natDegree := Polynomial.le_natDegree_of_mem_supp _ hi
        have hx1 : x ^ i ≤ (x + 1) ^ i := Nat.pow_le_pow_left (by omega) i
        have hx2 : (x + 1) ^ i ≤ (x + 1) ^ P.natDegree := Nat.pow_le_pow_right (by omega) hid
        exact Nat.mul_le_mul_left _ (hx1.trans hx2)
    _ = (P.sum (fun _ c => c)) * (x + 1) ^ P.natDegree := by
        unfold Polynomial.sum
        rw [← Finset.sum_mul]
    _ ≤ (P.sum (fun _ c => c) + 1) * (x + 1) ^ P.natDegree :=
        Nat.mul_le_mul_right _ (Nat.le_succ _)

theorem poly_compose_bound {f : List Bool → List Bool} (hf : Poly f) :
    ∃ (C : ℝ) (k : ℕ), 0 < C ∧
      ∀ (q : ℕ) [Fact q.Prime], 3 ≤ q →
        ∃ (M : Turing.TM2ComputableAux Bool Bool),
          ∀ n m : ℕ, q ^ (q ^ 2) * (n + 1) ^ (q - 1) ≤ m →
            ∀ h : Fin m → Fin n → ZMod q,
              HMBinPacking.OutputsWithin M (encodeSubsetSumInstance h)
                (f (unaryD q ++ encodeSubsetSumInstance h)) ⌊C * ((m : ℝ) + 1) ^ k⌋₊ := by
  let progUniv : PolyProgram id id f :=
    BooleanLists.packProgram.comp (hf.program.comp BooleanLists.unpackProgram)
  let P_total : Polynomial ℕ := Polynomial.C 4 * Polynomial.X + Polynomial.C 4 + progUniv.time
  obtain ⟨C0, k0, hC0, hP0⟩ := poly_eval_nat_bound P_total
  refine ⟨((C0 * 5 ^ k0 : ℕ) : ℝ), 3 * k0, by exact_mod_cast (Nat.mul_pos hC0 (Nat.pow_pos (by omega))), ?_⟩
  intro q _ hq
  let T_q := prependT (unaryD q)
  let M_q := Compose.machine (Transducer.machine T_q) progUniv.machine
  refine ⟨TMof M_q, fun n m hm h => ?_⟩
  let inp := encodeSubsetSumInstance h
  let mid := unaryD q ++ inp
  have h1 := Transducer.run_trace T_q inp
  rw [show T_q.run T_q.initial inp = mid from prependT_run_true (unaryD q) inp] at h1
  have hout := progUniv.outputs mid
  change Turing.TM2OutputsInTime progUniv.machine.tm mid (some (f mid)) (progUniv.time.eval mid.length) at hout
  have hev : StateTransition.EvalsToInTime progUniv.machine.step
      (progUniv.machine.initialCfg mid) (some (progUniv.machine.finalCfg (f mid)))
      (progUniv.time.eval mid.length) := by
    refine ⟨⟨hout.steps, ?_⟩, hout.steps_le_m⟩
    have hi : progUniv.machine.initialCfg mid = Turing.initList progUniv.machine.tm mid :=
      (progUniv.machine.init_eq mid).symm
    have ho : Option.map (Turing.haltList progUniv.machine.tm) (some (f mid)) =
        some (progUniv.machine.finalCfg (f mid)) :=
      congrArg some (progUniv.machine.halt_eq (f mid))
    exact (congrArg (fun x => (flip bind progUniv.machine.step)^[hout.steps] (some x)) hi).trans
      (hout.evals_in_steps.trans ho)
  have h2 := Trace.of_inTime hev
  have h12 := Compose.run (Transducer.machine T_q) progUniv.machine h1 h2
  have hmid_len : mid.length ≤ 4 * (m + 1) ^ 3 := mid_length_le hq hm h
  have hinp_len : inp.length ≤ mid.length := by simp [mid]
  have hsteps_le : inp.length + mid.length + 2 + 2 * mid.length + 2 + hev.steps ≤
      P_total.eval mid.length := by
    have hhev := hev.steps_le_m
    simp only [P_total, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega
  have hmono : P_total.eval mid.length ≤ P_total.eval (4 * (m + 1) ^ 3) :=
    polynomial_eval_mono P_total hmid_len
  have hpoly : P_total.eval (4 * (m + 1) ^ 3) ≤ C0 * 5 ^ k0 * (m + 1) ^ (3 * k0) := by
    have h1' := hP0 (4 * (m + 1) ^ 3)
    have hbase : 4 * (m + 1) ^ 3 + 1 ≤ 5 * (m + 1) ^ 3 := by
      have hpos : 1 ≤ (m + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
      omega
    calc P_total.eval (4 * (m + 1) ^ 3) ≤ C0 * (4 * (m + 1) ^ 3 + 1) ^ k0 := h1'
      _ ≤ C0 * (5 * (m + 1) ^ 3) ^ k0 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbase k0)
      _ = C0 * 5 ^ k0 * (m + 1) ^ (3 * k0) := by rw [mul_pow, ← pow_mul]; ring
  have hfloor : (C0 * 5 ^ k0 * (m + 1) ^ (3 * k0) : ℕ) =
      ⌊((C0 * 5 ^ k0 : ℕ) : ℝ) * ((m : ℝ) + 1) ^ (3 * k0)⌋₊ := by
    have hcast : ((C0 * 5 ^ k0 : ℕ) : ℝ) * ((m : ℝ) + 1) ^ (3 * k0) =
        ((C0 * 5 ^ k0 * (m + 1) ^ (3 * k0) : ℕ) : ℝ) := by push_cast; ring
    rw [hcast, Nat.floor_natCast]
  exact outputsWithin_of_trace M_q inp (f mid) h12
    (by rw [← hfloor]; exact hsteps_le.trans (hmono.trans hpoly))

end RuntimeBound

end T11B

theorem solution :
    ∃ (C : ℝ) (k : ℕ), 0 < C ∧
      ∀ (q : ℕ) [Fact q.Prime], 3 ≤ q →
        ∃ (M : Turing.TM2ComputableAux Bool Bool) (Alg : F3SubsetSum.Supplement.SubsetSumAlg q),
          ∀ n m : ℕ, q ^ (q ^ 2) * (n + 1) ^ (q - 1) ≤ m →
            F3SubsetSum.Supplement.SubsetSumComputesWithin M Alg n m ⌊C * ((m : ℝ) + 1) ^ k⌋₊ ∧
            ∀ h : Fin m → Fin n → ZMod q, F3SubsetSum.Supplement.IsZeroSubsetSumQ h (Alg n m h) := by
  obtain ⟨C, k, hC, hcomp⟩ := T11B.poly_compose_bound T11B.Poly.evalUniv_p
  refine ⟨C, k, hC, fun q _ hq => ?_⟩
  obtain ⟨M, hM⟩ := hcomp q hq
  refine ⟨M, T11B.alg q, fun n m hm => ⟨fun h => ?_, fun h => ?_⟩⟩
  · rw [← T11B.evalUniv_encodeSubset hq hm h]
    exact hM n m hm h
  · exact T11B.alg_correct hq hm h
