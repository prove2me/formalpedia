-- Prove2me | solution 1 for SetMultCost.proof_theorem_1_2_bound
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T01:50:22.423932+00:00
-- url     : https://prove2.me/submissions/3c01f557-e584-41a3-b06c-f6b63b5fe63f
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_16.hex_7a.Def_SetMultCost_Circuit
import Definitions.hex_92.hex_95.Def_SetMultCost_Circuit_HasProductDepthLE
import Definitions.hex_8d.hex_49.Def_SetMultCost_imm
import Definitions.hex_f7.hex_2a.Def_SetMultCost_fibF
import Definitions.hex_09.hex_66.Def_SetMultCost_cfDen
import Definitions.hex_cb.hex_82.Def_SetMultCost_alphaTildeDigits
import Theorems.hex_cd.hex_ec.Thm_SetMultCost_theorem_3_5
import Theorems.hex_ae.hex_9d.Thm_SetMultCost_corollary_2_7
import Theorems.hex_2b.hex_a9.Thm_SetMultCost_lemma_7_3
universe u

section
namespace SetMultCost
namespace Dev.B12

theorem den_mono (a : ℕ → ℤ) (ha : ∀ i, 1 ≤ i → 1 ≤ a i) :
    ∀ k, 1 ≤ cfDen a k ∧ cfDen a k ≤ cfDen a (k + 1) := by
  intro k
  induction k with
  | zero => have := ha 1 le_rfl; simp [cfDen]; omega
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    have h3 := ha (k + 2) (by omega)
    refine ⟨by omega, ?_⟩
    show cfDen a (k+1) ≤ a (k+2) * cfDen a (k+1) + cfDen a k
    nlinarith

theorem det (a : ℕ → ℤ) (k : ℕ) :
    cfNum a (k + 1) * cfDen a k - cfNum a k * cfDen a (k + 1) = (-1) ^ k := by
  induction k with
  | zero => simp [cfNum, cfDen]
  | succ k ih =>
    show (a (k+2) * cfNum a (k + 1) + cfNum a k) * cfDen a (k+1) -
      cfNum a (k+1) * (a (k+2) * cfDen a (k + 1) + cfDen a k) = (-1) ^ (k+1)
    rw [pow_succ]; linarith

theorem det2 (a : ℕ → ℤ) (k : ℕ) :
    cfNum a (k + 2) * cfDen a k - cfNum a k * cfDen a (k + 2) = (-1) ^ k * a (k + 2) := by
  have := det a k
  show (a (k+2) * cfNum a (k + 1) + cfNum a k) * cfDen a k -
      cfNum a k * (a (k+2) * cfDen a (k + 1) + cfDen a k) = _
  linear_combination (a (k+2)) * this

theorem ratio (a : ℕ → ℤ) (ha : ∀ i, 1 ≤ i → 1 ≤ a i) (k : ℕ) :
    (cfNum a (k + 2) : ℝ) / cfDen a (k + 2) - (cfNum a k : ℝ) / cfDen a k =
      (-1 : ℝ) ^ k * a (k + 2) / ((cfDen a k : ℝ) * cfDen a (k + 2)) := by
  have h0 : (0 : ℝ) < cfDen a k := by exact_mod_cast (den_mono a ha k).1
  have h2 : (0 : ℝ) < cfDen a (k+2) := by exact_mod_cast (den_mono a ha (k+2)).1
  have := congrArg (fun x : ℤ => (x : ℝ)) (det2 a k)
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one] at this
  field_simp
  linarith

theorem step (a : ℕ → ℤ) (ha : ∀ i, 1 ≤ i → 1 ≤ a i) (k : ℕ) :
    (cfNum a (k + 1) : ℝ) / cfDen a (k + 1) - (cfNum a k : ℝ) / cfDen a k =
      (-1 : ℝ) ^ k / ((cfDen a k : ℝ) * cfDen a (k + 1)) := by
  have h0 : (0 : ℝ) < cfDen a k := by exact_mod_cast (den_mono a ha k).1
  have h2 : (0 : ℝ) < cfDen a (k+1) := by exact_mod_cast (den_mono a ha (k+1)).1
  have := congrArg (fun x : ℤ => (x : ℝ)) (det a k)
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one] at this
  field_simp
  linarith

theorem den_grow (a : ℕ → ℤ) (ha : ∀ i, 1 ≤ i → 1 ≤ a i) (j : ℕ) :
    (j : ℤ) + 1 ≤ cfDen a (2 * j) := by
  induction j with
  | zero => simp [cfDen]
  | succ j ih =>
    have h1 := den_mono a ha (2 * j)
    have h2 := den_mono a ha (2 * j + 1)
    have h3 := ha (2 * j + 2) (by omega)
    have e : cfDen a (2 * (j + 1)) = a (2 * j + 2) * cfDen a (2 * j + 1) + cfDen a (2 * j) := rfl
    rw [e]; push_cast; nlinarith

theorem exists_cf (a : ℕ → ℤ) (ha : ∀ i, 1 ≤ i → 1 ≤ a i) :
    ∃ α : ℝ, IsCFValue a α ∧ (cfNum a 2 : ℝ) / cfDen a 2 ≤ α ∧ α ≤ (cfNum a 1 : ℝ) / cfDen a 1 := by
  set x : ℕ → ℝ := fun k => (cfNum a k : ℝ) / cfDen a k with hx
  have hq : ∀ n, (0 : ℝ) < cfDen a n := fun n => by exact_mod_cast (den_mono a ha n).1
  have hap : ∀ n, (1 : ℝ) ≤ a (n+2) := fun n => by exact_mod_cast ha (n+2) (by omega)
  have hev : ∀ j, x (2 * j) < x (2 * (j + 1)) := by
    intro j
    have := ratio a ha (2*j)
    have e : 2*(j+1) = 2*j+2 := by ring
    rw [e]
    have h3 : (0:ℝ) < (-1 : ℝ) ^ (2*j) * a (2*j + 2) / ((cfDen a (2*j) : ℝ) * cfDen a (2*j + 2)) := by
      rw [Even.neg_one_pow (by simp)]
      have := hq (2*j); have := hq (2*j+2); have := hap (2*j)
      positivity
    simp only [hx]; linarith
  have hod : ∀ j, x (2 * j + 1 + 2) < x (2 * j + 1) := by
    intro j
    have := ratio a ha (2*j+1)
    have h3 : (-1 : ℝ) ^ (2*j+1) * a (2*j+1 + 2) / ((cfDen a (2*j+1) : ℝ) * cfDen a (2*j+1 + 2)) < 0 := by
      rw [Odd.neg_one_pow (by simp)]
      have := hq (2*j+1); have := hq (2*j+1+2); have := hap (2*j+1)
      rw [neg_one_mul, neg_div]
      rw [neg_lt_zero]; positivity
    simp only [hx]; linarith
  have hmE : Monotone (fun j => x (2 * j)) := monotone_nat_of_le_succ (fun j => (hev j).le)
  have hmO : Antitone (fun j => x (2 * j + 1)) :=
    antitone_nat_of_succ_le (fun j => by
      have := hod j
      have e : 2*(j+1)+1 = 2*j+1+2 := by ring
      simp only [e]; exact this.le)
  have heo : ∀ j, x (2 * j) < x (2 * j + 1) := by
    intro j
    have := step a ha (2 * j)
    have h3 : (0:ℝ) < (-1 : ℝ) ^ (2*j) / ((cfDen a (2*j) : ℝ) * cfDen a (2*j + 1)) := by
      rw [Even.neg_one_pow (by simp)]
      have := hq (2*j); have := hq (2*j+1)
      positivity
    simp only [hx]; linarith
  have hcross : ∀ j j', x (2 * j) ≤ x (2 * j' + 1) := by
    intro j j'
    have h1 : x (2 * j) ≤ x (2 * max j j') := hmE (le_max_left _ _)
    have h2 : x (2 * max j j') < x (2 * max j j' + 1) := heo _
    have h3 : x (2 * max j j' + 1) ≤ x (2 * j' + 1) := hmO (le_max_right _ _)
    linarith
  have hbdd : BddAbove (Set.range fun j => x (2 * j)) := ⟨x 1, by
    rintro _ ⟨j, rfl⟩; simpa using hcross j 0⟩
  set L : ℝ := ⨆ j, x (2 * j) with hL
  have hLe : ∀ j, x (2 * j) ≤ L := fun j => le_ciSup hbdd j
  have hLo : ∀ j, L ≤ x (2 * j + 1) := fun j => ciSup_le (fun j' => hcross j' j)
  have hbetw : ∀ k, (x k ≤ L ∧ L ≤ x (k + 1)) ∨ (x (k + 1) ≤ L ∧ L ≤ x k) := by
    intro k
    rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
    · left; exact ⟨hLe j, hLo j⟩
    · right
      have e : 2 * j + 1 + 1 = 2 * (j + 1) := by ring
      rw [e]; exact ⟨hLe (j+1), hLo j⟩
  have hq1 : ∀ k : ℕ, (k : ℤ) + 1 ≤ 2 * cfDen a k := by
    intro k
    rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
    · have h3 := den_grow a ha j
      push_cast; omega
    · have h3 := den_grow a ha j
      have h4 := den_mono a ha (2 * j)
      push_cast; omega
  have hbound : ∀ k, |x k - L| ≤ 1 / (cfDen a k : ℝ) := by
    intro k
    have hs := step a ha k
    have hqk := hq k
    have hqk1 := hq (k+1)
    have hge : (1:ℝ) ≤ cfDen a (k+1) := by exact_mod_cast (den_mono a ha (k+1)).1
    have habs : |x (k+1) - x k| ≤ 1 / (cfDen a k : ℝ) := by
      have : x (k+1) - x k = (-1 : ℝ) ^ k / ((cfDen a k : ℝ) * cfDen a (k + 1)) := hs
      rw [this, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos hqk, abs_of_pos hqk1]
      rw [div_le_div_iff₀ (by positivity) hqk]
      nlinarith
    rcases hbetw k with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [abs_le] at habs ⊢; constructor <;> linarith [habs.1, habs.2]
    · rw [abs_le] at habs ⊢; constructor <;> linarith [habs.1, habs.2]
  have hlim : Filter.Tendsto x Filter.atTop (nhds L) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have hz : Filter.Tendsto (fun k : ℕ => 2 * (1 / ((k : ℝ) + 1))) Filter.atTop (nhds 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
    have hb2 : ∀ k : ℕ, 1 / (cfDen a k : ℝ) ≤ 2 * (1 / ((k : ℝ) + 1)) := by
      intro k
      have h := hq1 k
      have h' : (k : ℝ) + 1 ≤ 2 * cfDen a k := by exact_mod_cast h
      have := hq k
      rw [← mul_div_assoc, mul_one, div_le_div_iff₀ this (by positivity)]
      linarith
    exact squeeze_zero (fun k => dist_nonneg) (fun k => by rw [Real.dist_eq]; exact (hbound k).trans (hb2 k)) hz
  refine ⟨L, ⟨ha, hlim⟩, ?_, ?_⟩
  · exact hLe 1
  · exact hLo 0


section Size
open MvPolynomial
variable {σ F : Type*} [Field F]

theorem nodeValue_add (Φ : Circuit σ F) (v : Fin Φ.numNodes) (cs : List (Fin Φ.numNodes))
    (h : Φ.gate v = .add cs) : Φ.nodeValue v = (cs.map Φ.nodeValue).sum := by
  rw [Circuit.nodeValue]; split <;> simp_all

theorem nodeValue_mul (Φ : Circuit σ F) (v : Fin Φ.numNodes) (cs : List (Fin Φ.numNodes))
    (h : Φ.gate v = .mul cs) : Φ.nodeValue v = (cs.map Φ.nodeValue).prod := by
  rw [Circuit.nodeValue]; split <;> simp_all

theorem nodeValue_var (Φ : Circuit σ F) (v : Fin Φ.numNodes) (x : σ)
    (h : Φ.gate v = .var x) : Φ.nodeValue v = MvPolynomial.X x := by
  rw [Circuit.nodeValue]; split <;> simp_all

theorem nodeValue_const (Φ : Circuit σ F) (v : Fin Φ.numNodes) (a : F)
    (h : Φ.gate v = .const a) : Φ.nodeValue v = MvPolynomial.C a := by
  rw [Circuit.nodeValue]; split <;> simp_all

open Classical in
/-- label of a node: the variable of a variable leaf. -/
noncomputable def lab (Φ : Circuit σ F) (v : Fin Φ.numNodes) : Finset σ :=
  match Φ.gate v with
  | .var x => {x}
  | _ => ∅

open Classical in
noncomputable def kids (Φ : Circuit σ F) : Finset (Fin Φ.numNodes) :=
  Finset.univ.biUnion fun v => (Φ.gate v).children.toFinset

open Classical in
noncomputable def kidLabs (Φ : Circuit σ F) : Finset σ := (kids Φ).biUnion (lab Φ)

open Classical in
theorem vars_sub (Φ : Circuit σ F) :
    ∀ v : Fin Φ.numNodes, (Φ.nodeValue v).vars ⊆ kidLabs Φ ∪ lab Φ v := by
  suffices H : ∀ N : ℕ, ∀ v : Fin Φ.numNodes, v.val = N → (Φ.nodeValue v).vars ⊆ kidLabs Φ ∪ lab Φ v from
    fun v => H _ v rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ihN =>
  intro v hvN
  have ih : ∀ c < v, (Φ.nodeValue c).vars ⊆ kidLabs Φ ∪ lab Φ c := fun c hc =>
    ihN c.val (by rw [← hvN]; exact hc) c rfl
  have hchild : ∀ c ∈ (Φ.gate v).children, (Φ.nodeValue c).vars ⊆ kidLabs Φ := by
    intro c hc x hx
    have h1 := ih c (Φ.acyclic v c hc) hx
    have hck : c ∈ kids Φ := by
      simp only [kids, Finset.mem_biUnion, Finset.mem_univ, true_and, List.mem_toFinset]
      exact ⟨v, hc⟩
    rcases Finset.mem_union.1 h1 with h | h
    · exact h
    · simp only [kidLabs, Finset.mem_biUnion]; exact ⟨c, hck, h⟩
  cases hg : Φ.gate v with
  | var x =>
    rw [nodeValue_var Φ v x hg]
    intro y hy
    simp only [vars_X, Finset.mem_singleton] at hy
    subst hy
    simp [lab, hg]
  | const a =>
    rw [nodeValue_const Φ v a hg]; simp
  | add cs =>
    rw [nodeValue_add Φ v cs hg]
    intro x hx
    apply Finset.mem_union_left
    have hcs : ∀ c ∈ cs, (Φ.nodeValue c).vars ⊆ kidLabs Φ := fun c hc =>
      hchild c (by simp [hg, Gate.children, hc])
    clear ih hchild hg
    induction cs with
    | nil => simp at hx
    | cons c cs ihc =>
      simp only [List.map_cons, List.sum_cons] at hx
      rcases Finset.mem_union.1 (vars_add_subset _ _ hx) with h | h
      · exact hcs c (by simp) h
      · exact ihc h (fun c' hc' => hcs c' (by simp [hc']))
  | mul cs =>
    rw [nodeValue_mul Φ v cs hg]
    intro x hx
    apply Finset.mem_union_left
    have hcs : ∀ c ∈ cs, (Φ.nodeValue c).vars ⊆ kidLabs Φ := fun c hc =>
      hchild c (by simp [hg, Gate.children, hc])
    clear ih hchild hg
    induction cs with
    | nil => simp at hx
    | cons c cs ihc =>
      simp only [List.map_cons, List.prod_cons] at hx
      rcases Finset.mem_union.1 (vars_mul _ _ hx) with h | h
      · exact hcs c (by simp) h
      · exact ihc h (fun c' hc' => hcs c' (by simp [hc']))

open Classical in
theorem card_vars_le_size (Φ : Circuit σ F) (h : 2 ≤ Φ.value.vars.card) :
    Φ.value.vars.card ≤ Φ.size := by
  have h1 := vars_sub Φ Φ.root
  have hroot : lab Φ Φ.root = ∅ := by
    cases hg : Φ.gate Φ.root with
    | var x =>
      exfalso
      have : Φ.value = MvPolynomial.X x := nodeValue_var Φ Φ.root x hg
      rw [this, vars_X] at h
      simp at h
    | const a => simp [lab, hg]
    | add cs => simp [lab, hg]
    | mul cs => simp [lab, hg]
  rw [hroot, Finset.union_empty] at h1
  have h2 : (kidLabs Φ).card ≤ (kids Φ).card := by
    unfold kidLabs
    calc _ ≤ ∑ c ∈ kids Φ, (lab Φ c).card := Finset.card_biUnion_le
      _ ≤ ∑ c ∈ kids Φ, 1 := by
        apply Finset.sum_le_sum; intro c _
        unfold lab; split <;> simp
      _ = _ := by simp
  have h3 : (kids Φ).card ≤ Φ.size := by
    unfold kids Circuit.size
    calc _ ≤ ∑ v, ((Φ.gate v).children.toFinset).card := Finset.card_biUnion_le
      _ ≤ _ := Finset.sum_le_sum fun v _ => List.toFinset_card_le _
  exact (Finset.card_le_card h1).trans (h2.trans h3)

end Size

section ImmVars
open MvPolynomial

theorem eval_imm (F : Type*) [Field F] (n d : ℕ) (hn : 0 < n) (g : IMMVar n d → F) :
    eval g (imm F n d) =
      (List.ofFn fun i : Fin d => (Matrix.of fun a b : Fin n => g (i, a, b))).prod ⟨0, hn⟩ ⟨0, hn⟩ := by
  unfold imm
  rw [dif_pos hn]
  have := map_list_prod (eval g).mapMatrix
    (List.ofFn fun i : Fin d =>
      (Matrix.of fun a b : Fin n => (MvPolynomial.X (i, a, b) : MvPolynomial (IMMVar n d) F)))
  have h2 := congrFun (congrFun this ⟨0, hn⟩) ⟨0, hn⟩
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply] at h2
  rw [h2, List.map_ofFn]
  have e : ((⇑(eval g).mapMatrix) ∘ fun i : Fin d =>
      (Matrix.of fun a b : Fin n => (MvPolynomial.X (i, a, b) : MvPolynomial (IMMVar n d) F))) =
      fun i : Fin d => (Matrix.of fun a b : Fin n => g (i, a, b)) := by
    funext i
    ext a b
    simp
  rw [e]

/-- the test assignment -/
def gt (F : Type*) [Field F] (n k : ℕ) (b : Fin n) (t : F) : IMMVar n (k + 2) → F :=
  fun x => if x.1.val = 0 then (if x.2.1.val = 0 ∧ x.2.2 = b then t else 0)
    else if x.1.val = 1 then (if x.2.1 = b ∧ x.2.2.val = 0 then 1 else 0)
    else (if x.2.1 = x.2.2 then 1 else 0)

theorem eval_imm_gt (F : Type*) [Field F] (n k : ℕ) (hn : 0 < n) (b : Fin n) (t : F) :
    eval (gt F n k b t) (imm F n (k + 2)) = t := by
  rw [eval_imm F n (k+2) hn]
  rw [List.ofFn_succ, List.ofFn_succ]
  have hrest : (List.ofFn fun i : Fin k => (Matrix.of fun a c : Fin n =>
      gt F n k b t (i.succ.succ, a, c))).prod = 1 := by
    apply List.prod_eq_one
    intro M hM
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hM
    ext a c
    simp [gt, Matrix.one_apply]
  rw [List.prod_cons, List.prod_cons, hrest, mul_one]
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single b]
  · simp [gt]
  · intro c _ hc
    simp only [gt]
    simp [hc]
  · simp

theorem mem_vars_imm (F : Type*) [Field F] (n d : ℕ) (hn : 0 < n) (hd : 2 ≤ d) (b : Fin n) :
    ((⟨0, by omega⟩ : Fin d), (⟨0, hn⟩ : Fin n), b) ∈ (imm F n d).vars := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
  by_contra hmem
  have h0 := eval_imm_gt F n k hn b 0
  have h1 := eval_imm_gt F n k hn b 1
  have : eval (gt F n k b 0) (imm F n (k + 2)) = eval (gt F n k b 1) (imm F n (k + 2)) := by
    show eval₂Hom (RingHom.id F) _ _ = eval₂Hom (RingHom.id F) _ _
    apply eval₂Hom_congr' rfl _ rfl
    intro x hx _
    have : x ≠ ((⟨0, by omega⟩ : Fin (k+2)), (⟨0, hn⟩ : Fin n), b) := fun h => hmem (h ▸ hx)
    obtain ⟨i, a, c⟩ := x
    have hne : ¬ (i.val = 0 ∧ a.val = 0 ∧ c = b) := by
      rintro ⟨h1, h2, h3⟩
      apply this
      have e1 : i = ⟨0, by omega⟩ := Fin.ext h1
      have e2 : a = ⟨0, hn⟩ := Fin.ext h2
      rw [e1, e2, h3]
    simp only [gt]
    by_cases hi : i.val = 0
    · simp only [hi, if_true]
      have : ¬ (a.val = 0 ∧ c = b) := fun h => hne ⟨hi, h.1, h.2⟩
      simp [this]
    · simp [hi]
  rw [h0, h1] at this
  exact zero_ne_one this

theorem card_vars_imm (F : Type*) [Field F] (n d : ℕ) (hn : 0 < n) (hd : 2 ≤ d) :
    n ≤ (imm F n d).vars.card := by
  have hinj : Function.Injective (fun b : Fin n => ((⟨0, by omega⟩ : Fin d), (⟨0, hn⟩ : Fin n), b)) := by
    intro b b' h; simpa using h
  calc n = (Finset.univ : Finset (Fin n)).card := by simp
    _ = (Finset.univ.image fun b : Fin n => ((⟨0, by omega⟩ : Fin d), (⟨0, hn⟩ : Fin n), b)).card :=
        (Finset.card_image_of_injective _ hinj).symm
    _ ≤ _ := Finset.card_le_card (by
        intro x hx
        simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx
        obtain ⟨b, rfl⟩ := hx
        exact mem_vars_imm F n d hn hd b)

theorem size_ge_n (F : Type*) [Field F] (n d : ℕ) (hn : 2 ≤ n) (hd : 2 ≤ d)
    (Φ : Circuit (IMMVar n d) F) (h : Φ.value = imm F n d) : n ≤ Φ.size := by
  have := card_vars_imm F n d (by omega) hd
  rw [← h] at this
  exact this.trans (card_vars_le_size Φ (by omega))

end ImmVars

section Analysis

theorem final_ineq (e : ℝ) (he : 0 < e) (K4 : ℕ) (hK4 : 1 ≤ K4) (d n s : ℕ) (hd : 2 ≤ d)
    (hn : 4 ≤ n) (hs : n ≤ s) (S2 : ℝ)
    (hS2 : S2 ≤ ((d : ℝ) ^ d * ((s : ℝ) + 1)) ^ K4)
    (H : (2 : ℝ) ^ (-(3 * (d : ℝ) / 2)) * (1 / (n : ℝ) ^ (1 : ℝ)) ≤ S2 * (n : ℝ) ^ (-e)) :
    (d : ℝ) ^ (-(3 * (d : ℝ))) * (n : ℝ) ^ (e / (2 * (K4 : ℝ))) ≤ (s : ℝ) := by
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hsR : (n : ℝ) ≤ s := by exact_mod_cast hs
  have hn0 : (0 : ℝ) < n := by linarith
  have hd0 : (0 : ℝ) < d := by linarith
  have hK : (1 : ℝ) ≤ K4 := by exact_mod_cast hK4
  have hs1 : (1 : ℝ) ≤ s := by linarith
  have hdneg : (d : ℝ) ^ (-(3 * (d : ℝ))) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  by_cases he2 : e ≤ 2
  · calc (d : ℝ) ^ (-(3 * (d : ℝ))) * (n : ℝ) ^ (e / (2 * (K4 : ℝ)))
        ≤ 1 * (n : ℝ) ^ (1 : ℝ) := by
          apply mul_le_mul hdneg _ (by positivity) (by norm_num)
          apply Real.rpow_le_rpow_of_exponent_le (by linarith)
          rw [div_le_one (by linarith)]; linarith
      _ ≤ s := by rw [Real.rpow_one, one_mul]; exact hsR
  · push Not at he2
    set y : ℝ := (n : ℝ) ^ (e / (2 * (K4 : ℝ))) with hy
    have hy0 : 0 < y := by positivity
    have hyK : y ^ K4 = (n : ℝ) ^ (e / 2) := by
      rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
      congr 1; field_simp
    -- multiply H by n^e
    have hne : (0 : ℝ) < (n : ℝ) ^ e := by positivity
    have h1 : (2 : ℝ) ^ (-(3 * (d : ℝ) / 2)) * (n : ℝ) ^ (e - 1) ≤ S2 := by
      have := mul_le_mul_of_nonneg_right H hne.le
      have e1 : (S2 * (n : ℝ) ^ (-e)) * (n : ℝ) ^ e = S2 := by
        rw [mul_assoc, ← Real.rpow_add hn0]; simp
      have e2 : (2 : ℝ) ^ (-(3 * (d : ℝ) / 2)) * (1 / (n : ℝ) ^ (1 : ℝ)) * (n : ℝ) ^ e =
          (2 : ℝ) ^ (-(3 * (d : ℝ) / 2)) * (n : ℝ) ^ (e - 1) := by
        rw [Real.rpow_sub hn0, Real.rpow_one]; field_simp
      linarith
    have h2 : (n : ℝ) ^ (e / 2) ≤ (n : ℝ) ^ (e - 1) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have hc : (0 : ℝ) < (2 : ℝ) ^ (3 * (d : ℝ) / 2) := by positivity
    have hc1 : (1 : ℝ) ≤ (2 : ℝ) ^ (3 * (d : ℝ) / 2) :=
      Real.one_le_rpow (by norm_num) (by positivity)
    have h3 : y ^ K4 ≤ ((2 : ℝ) ^ (3 * (d : ℝ) / 2) * ((d : ℝ) ^ d * ((s : ℝ) + 1))) ^ K4 := by
      have hneg : (2 : ℝ) ^ (-(3 * (d : ℝ) / 2)) = ((2 : ℝ) ^ (3 * (d : ℝ) / 2))⁻¹ :=
        Real.rpow_neg (by norm_num) _
      have h4 : (2 : ℝ) ^ (-(3 * (d : ℝ) / 2)) * y ^ K4 ≤ ((d : ℝ) ^ d * ((s : ℝ) + 1)) ^ K4 := by
        rw [hyK]
        calc _ ≤ (2 : ℝ) ^ (-(3 * (d : ℝ) / 2)) * (n : ℝ) ^ (e - 1) :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
          _ ≤ S2 := h1
          _ ≤ _ := hS2
      rw [hneg] at h4
      have h5 : y ^ K4 ≤ (2 : ℝ) ^ (3 * (d : ℝ) / 2) * ((d : ℝ) ^ d * ((s : ℝ) + 1)) ^ K4 := by
        have := mul_le_mul_of_nonneg_left h4 hc.le
        rwa [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at this
      calc y ^ K4 ≤ _ := h5
        _ ≤ ((2 : ℝ) ^ (3 * (d : ℝ) / 2)) ^ K4 * ((d : ℝ) ^ d * ((s : ℝ) + 1)) ^ K4 := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact le_self_pow₀ hc1 (by omega)
        _ = _ := (mul_pow _ _ _).symm
    have h6 : y ≤ (2 : ℝ) ^ (3 * (d : ℝ) / 2) * ((d : ℝ) ^ d * ((s : ℝ) + 1)) :=
      (pow_le_pow_iff_left₀ hy0.le (by positivity) (by omega)).1 h3
    have h7 : (2 : ℝ) ^ (3 * (d : ℝ) / 2) * ((d : ℝ) ^ d * ((s : ℝ) + 1)) ≤
        (d : ℝ) ^ (3 * (d : ℝ)) * s := by
      have a1 : (2 : ℝ) ^ (3 * (d : ℝ) / 2 + 1) ≤ (d : ℝ) ^ (3 * (d : ℝ) / 2 + 1) :=
        Real.rpow_le_rpow (by norm_num) hdR (by positivity)
      have a2 : (d : ℝ) ^ (3 * (d : ℝ) / 2 + 1) ≤ (d : ℝ) ^ (2 * (d : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      have a3 : (d : ℝ) ^ (3 * (d : ℝ)) = (d : ℝ) ^ (2 * (d : ℝ)) * (d : ℝ) ^ d := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hd0]; congr 1; ring
      have a4 : (2 : ℝ) ^ (3 * (d : ℝ) / 2 + 1) = (2 : ℝ) ^ (3 * (d : ℝ) / 2) * 2 := by
        rw [Real.rpow_add (by norm_num), Real.rpow_one]
      have hdd : (0 : ℝ) < (d : ℝ) ^ d := by positivity
      calc (2 : ℝ) ^ (3 * (d : ℝ) / 2) * ((d : ℝ) ^ d * ((s : ℝ) + 1))
          ≤ (2 : ℝ) ^ (3 * (d : ℝ) / 2) * ((d : ℝ) ^ d * (2 * s)) := by
            apply mul_le_mul_of_nonneg_left _ hc.le
            apply mul_le_mul_of_nonneg_left _ hdd.le
            linarith
        _ = ((2 : ℝ) ^ (3 * (d : ℝ) / 2) * 2) * (d : ℝ) ^ d * s := by ring
        _ ≤ (d : ℝ) ^ (2 * (d : ℝ)) * (d : ℝ) ^ d * s := by
            rw [← a4]
            have := a1.trans a2
            have : 0 ≤ (d : ℝ) ^ d * s := by positivity
            nlinarith
        _ = _ := by rw [a3]
    have h8 : y ≤ (d : ℝ) ^ (3 * (d : ℝ)) * s := h6.trans h7
    have h9 : (d : ℝ) ^ (-(3 * (d : ℝ))) * (d : ℝ) ^ (3 * (d : ℝ)) = 1 := by
      rw [← Real.rpow_add hd0]; simp
    have hpos : 0 < (d : ℝ) ^ (-(3 * (d : ℝ))) := by positivity
    calc (d : ℝ) ^ (-(3 * (d : ℝ))) * y ≤ (d : ℝ) ^ (-(3 * (d : ℝ))) * ((d : ℝ) ^ (3 * (d : ℝ)) * s) :=
          mul_le_mul_of_nonneg_left h8 hpos.le
      _ = s := by rw [← mul_assoc, h9, one_mul]

end Analysis

end Dev.B12

open Dev.B12 in
theorem chk_proof_theorem_1_2_bound (Δ : ℕ) (hΔ : 1 ≤ Δ) :
    ∃ K c₁ : ℝ, 0 < K ∧ 0 < c₁ ∧ ∃ n₀ : ℕ,
      ∀ (F : Type u) [Field F] (p : ℕ), p.Prime → ∀ [CharP F p] (n d M : ℕ), n₀ ≤ n → 2 ≤ d →
        200 * p ^ 2 ≤ M → (2 : ℝ) / 3 * (M : ℝ) ^ R Δ ≤ (d : ℝ) → d ≤ M ^ R Δ →
        2 * (d : ℝ) ≤ Real.logb 2 n → (d : ℝ) ≤ √(n : ℝ) →
        ∀ Φ : Circuit (IMMVar n d) F, Φ.value = imm F n d → Φ.HasProductDepthLE Δ →
          (d : ℝ) ^ (-(K * (d : ℝ))) *
              (n : ℝ) ^ (c₁ * (d : ℝ) ^ (1 / (R Δ : ℝ)) / (p : ℝ) ^ 2) ≤ (Φ.size : ℝ) := by
  obtain ⟨c0, hc0, n0a, h73⟩ := SetMultCost.lemma_7_3.{u}
  obtain ⟨K3, h35⟩ := SetMultCost.theorem_3_5.{u, 0} Δ
  have hK4 : (0 : ℝ) < ((K3 + 1 : ℕ) : ℝ) := by positivity
  refine ⟨3, c0 / (2 * ((K3 + 1 : ℕ) : ℝ)), by norm_num, by positivity, max n0a 4, ?_⟩
  intro F _ p hp _ n d M hn hd hM hdlow hdup hlog hsq Φ hΦ hdepth
  have hn0a : n0a ≤ n := le_trans (le_max_left _ _) hn
  have hn4 : 4 ≤ n := le_trans (le_max_right _ _) hn
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  -- the real alpha
  have hM1 : 1 ≤ M := by nlinarith
  have ha : ∀ i, 1 ≤ i → 1 ≤ alphaTildeDigits M p i := by
    intro i hi
    match i, hi with
    | 1, _ => simp [alphaTildeDigits]
    | 2, _ => simp [alphaTildeDigits]; omega
    | k + 3, _ =>
      simp only [alphaTildeDigits]
      exact one_le_pow₀ (by exact_mod_cast hM1)
  obtain ⟨α, hcf, hlo, hhi⟩ := exists_cf _ ha
  have hnum2 : (cfNum (alphaTildeDigits M p) 2 : ℝ) / cfDen (alphaTildeDigits M p) 2 =
      2 * p / (2 * p + 1) := by
    simp [cfNum, cfDen, alphaTildeDigits]
  have hnum1 : (cfNum (alphaTildeDigits M p) 1 : ℝ) / cfDen (alphaTildeDigits M p) 1 = 1 := by
    simp [cfNum, cfDen, alphaTildeDigits]
  rw [hnum2] at hlo
  rw [hnum1] at hhi
  have hα12 : (1 : ℝ) / 2 ≤ α := by
    refine le_trans ?_ hlo
    have hp1R : (1 : ℝ) ≤ p := by exact_mod_cast hp1
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  have hα0 : 0 < α := by linarith
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn4
  have hdn : (d : ℝ) ≤ (n : ℝ) ^ α := by
    refine hsq.trans ?_
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) hα12
  -- corollary 2.7
  obtain ⟨P, ρ, hpp, hsm, hrr, hcl, hcirc⟩ :=
    SetMultCost.corollary_2_7 F α hα0 hhi n d hn4 (by omega)
  obtain ⟨Φ1, hv1, hsz1, hdep1, -⟩ := hcirc Φ hΦ
  obtain ⟨Φ2, hv2, hsm2, hres2, hsz2⟩ :=
    h35 F p hp d (by omega) (Var d (sizeFn P ⌊(n : ℝ) ^ α⌋₊ n)) Sigma.fst Φ1
      (by rw [hv1]; exact hsm) (hdep1 Δ hdepth)
  have h7 := h73 F Δ p M d n α hΔ hp1 hd hn0a hdlow hdup hM hcf hdn P Φ2 hres2 hsm2
    (by rw [hv2, hv1]; exact hsm)
  rw [hv2, hv1] at h7
  -- lower bound of relative rank
  have hclause := hcl hlog
  have hn1 : (1 : ℝ) ≤ n := by linarith
  have hlow : (2 : ℝ) ^ (-(3 * (d : ℝ) / 2)) * (1 / (n : ℝ) ^ (1 : ℝ)) ≤
      relrk n α P Finset.univ (projection F ρ (imm F n d)) := by
    refine le_trans ?_ hrr
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply one_div_le_one_div_of_le (by positivity)
    apply Real.rpow_le_rpow_of_exponent_le hn1
    linarith
  have hH := hlow.trans h7
  have hsize : n ≤ Φ.size := size_ge_n F n d (by omega) hd Φ hΦ
  have hS2 : (Φ2.size : ℝ) ≤ ((d : ℝ) ^ d * ((Φ.size : ℝ) + 1)) ^ (K3 + 1) := by
    have h1 : Φ2.size ≤ (d ^ d * (Φ.size + 1)) ^ K3 := by rw [← hsz1]; exact hsz2
    have h2 : ((Φ2.size : ℕ) : ℝ) ≤ (((d : ℝ) ^ d * ((Φ.size : ℝ) + 1)) ^ K3) := by
      exact_mod_cast h1
    refine h2.trans ?_
    apply pow_le_pow_right₀ _ (by omega)
    have : (1 : ℝ) ≤ (d : ℝ) ^ d := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ d))
    have : (1 : ℝ) ≤ (Φ.size : ℝ) + 1 := by linarith [(Nat.cast_nonneg Φ.size : (0:ℝ) ≤ Φ.size)]
    nlinarith
  have he : 0 < c0 * (d : ℝ) ^ (1 / (R Δ : ℝ)) / (p : ℝ) ^ 2 := by
    have : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    positivity
  have key := final_ineq _ he (K3 + 1) (by omega) d n Φ.size hd hn4 hsize _ hS2
    (by simpa using hH)
  have e1 : c0 / (2 * ((K3 + 1 : ℕ) : ℝ)) * (d : ℝ) ^ (1 / (R Δ : ℝ)) / (p : ℝ) ^ 2 =
      c0 * (d : ℝ) ^ (1 / (R Δ : ℝ)) / (p : ℝ) ^ 2 / (2 * ((K3 + 1 : ℕ) : ℝ)) := by
    field_simp
  rw [e1]
  exact key

end SetMultCost
end

theorem solution : type_of% @SetMultCost.chk_proof_theorem_1_2_bound := @SetMultCost.chk_proof_theorem_1_2_bound
