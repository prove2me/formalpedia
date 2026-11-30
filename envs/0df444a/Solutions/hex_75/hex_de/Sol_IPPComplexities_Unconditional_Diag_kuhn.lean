-- Prove2me | solution 1 for IPPComplexities.Unconditional.Diag.kuhn
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:53:52.475664+00:00
-- url     : https://prove2.me/submissions/dd7dc571-466b-4cfc-964a-44fc515502f6

import Definitions.hex_3a.hex_13.Def_IPPComplexities_Unconditional_DiagLaw
namespace IPPComplexities.Unconditional.Diag
namespace Kuhn
theorem bit_idx (l : List Bool) (i : ℕ) :
    bit (idx l) i = if h : i < l.length then (if l[i] then 1 else 0) else 0 := by
  induction l generalizing i with
  | nil => simp [bit, idx]
  | cons b l ih =>
    cases i with
    | zero =>
      simp only [bit, idx, pow_zero, Nat.div_one, List.length_cons, Nat.zero_lt_succ, dite_true,
        List.getElem_cons_zero]
      cases b <;> simp <;> omega
    | succ i =>
      have h1 : ((if b then 1 else 0) + 2 * idx l) / 2 ^ (i + 1) = idx l / 2 ^ i := by
        rw [pow_succ', ← Nat.div_div_eq_div_mul]
        congr 1
        cases b <;> simp <;> omega
      simp only [bit, idx, h1, List.length_cons, List.getElem_cons_succ]
      have := ih i
      simp only [bit] at this
      rw [this]
      by_cases h : i < l.length
      · simp [h]
      · simp [h]
theorem idx_lt (l : List Bool) : idx l < 2 ^ l.length := by
  induction l with
  | nil => simp [idx]
  | cons b l ih =>
    simp only [idx, List.length_cons, pow_succ]
    cases b <;> simp <;> omega
def tab {n : ℕ} (g : Fin (slots n) → Bool) : ℕ := idx (List.ofFn g)
theorem tab_lt {n : ℕ} (g : Fin (slots n) → Bool) : tab g < 2 ^ slots n := by
  have := idx_lt (List.ofFn g)
  simpa [tab] using this
theorem bit_tab {n : ℕ} (g : Fin (slots n) → Bool) (j : ℕ) :
    bit (tab g) j = if h : j < slots n then (if g ⟨j, h⟩ then 1 else 0) else 0 := by
  unfold tab
  rw [bit_idx]
  simp [List.length_ofFn, List.getElem_ofFn]
theorem heapIdx_append (t : List Bool) (b : Bool) :
    heapIdx (t ++ [b]) = 2 * heapIdx t + if b then 1 else 0 := by
  simp [heapIdx, List.foldl_append]
theorem heapIdx_bounds (t : List Bool) :
    2 ^ t.length ≤ heapIdx t ∧ heapIdx t < 2 ^ (t.length + 1) := by
  induction t using List.reverseRecOn with
  | nil => simp [heapIdx]
  | append_singleton t b ih =>
    rw [heapIdx_append]
    simp only [List.length_append, List.length_singleton, pow_succ]
    cases b <;> simp <;> omega
theorem heapPath_heapIdx (t : List Bool) : heapPath (heapIdx t) = t := by
  induction t using List.reverseRecOn with
  | nil => simp [heapIdx, heapPath]
  | append_singleton t b ih =>
    have hb := (heapIdx_bounds t).1
    have h1 : 1 ≤ 2 ^ t.length := Nat.one_le_two_pow
    rw [heapIdx_append, heapPath]
    have h2 : ¬ (2 * heapIdx t + (if b then 1 else 0) ≤ 1) := by cases b <;> simp <;> omega
    rw [dif_neg h2]
    have h3 : (2 * heapIdx t + (if b then 1 else 0)) / 2 = heapIdx t := by
      cases b <;> simp <;> omega
    have h4 : decide ((2 * heapIdx t + (if b then 1 else 0)) % 2 = 1) = b := by
      cases b <;> simp <;> omega
    rw [h3, h4, ih]
theorem accProb_nonneg (o : PMF Outcome) : 0 ≤ accProb o := ENNReal.toReal_nonneg
theorem accProb_le_one (o : PMF Outcome) : accProb o ≤ 1 := by
  unfold accProb
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact PMF.coe_le_one _ _)
theorem accProb_map_addQuery (o : PMF Outcome) : accProb (o.map addQuery) = accProb o := by
  unfold accProb
  rw [PMF.map_comp]
  rfl
theorem accProb_map_addBit (o : PMF Outcome) : accProb (o.map addBit) = accProb o := by
  unfold accProb
  rw [PMF.map_comp]
  rfl
theorem accProb_pure (b : Bool) : accProb (PMF.pure (⟨b, 0, 0⟩ : Outcome)) = if b then 1 else 0 := by
  unfold accProb
  rw [PMF.pure_map]
  cases b <;> simp [PMF.pure_apply]
theorem accProb_bind_bool (p : PMF Bool) (f : Bool → PMF Outcome) :
    accProb (p.bind f) = (p false).toReal * accProb (f false) + (p true).toReal * accProb (f true) := by
  unfold accProb
  rw [PMF.map_bind, PMF.bind_apply, tsum_fintype, Fintype.sum_bool,
    ENNReal.toReal_add (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))
      (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul]
  ring
theorem play_local {n : ℕ} (y : Input n) (P P' : Prover) :
    ∀ (s : Plan n) (t : List Bool), (∀ u, t <+: u → P u = P' u) →
      play y P s t = play y P' s t := by
  intro s
  induction s with
  | halt b => intro t _; simp [play]
  | query i l r ihl ihr =>
    intro t h
    simp only [play]
    rw [ihl t h, ihr t h]
  | send b s ih =>
    intro t h
    simp only [play]
    rw [ih (t ++ [b]) (fun u hu => h u ((List.prefix_append t [b]).trans hu))]
  | receive l r ihl ihr =>
    intro t h
    simp only [play]
    rw [h t (List.prefix_refl t),
      ihl (t ++ [false]) (fun u hu => h u ((List.prefix_append t [false]).trans hu)),
      ihr (t ++ [true]) (fun u hu => h u ((List.prefix_append t [true]).trans hu))]
noncomputable def q {n : ℕ} (Pb : Prover) (τ : Fin (slots n)) (c : Bool) : ℝ :=
  (Pb (heapPath τ) c).toReal
noncomputable def wt {n : ℕ} (Pb : Prover) (g : Fin (slots n) → Bool) : ℝ :=
  ∏ τ, q Pb τ (g τ)
theorem q_sum {n : ℕ} (Pb : Prover) (τ : Fin (slots n)) : q Pb τ false + q Pb τ true = 1 := by
  unfold q
  rw [← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  have h := PMF.tsum_coe (Pb (heapPath τ))
  rw [tsum_fintype, Fintype.sum_bool] at h
  rw [add_comm, h]
  simp
theorem wt_nonneg {n : ℕ} (Pb : Prover) (g : Fin (slots n) → Bool) : 0 ≤ wt Pb g :=
  Finset.prod_nonneg (fun _ _ => ENNReal.toReal_nonneg)
theorem sum_wt {n : ℕ} (Pb : Prover) : ∑ g : Fin (slots n) → Bool, wt Pb g = 1 := by
  unfold wt
  rw [← Fintype.prod_sum (fun τ c => q Pb τ c)]
  simp [add_comm (q Pb _ true), q_sum]
theorem sum_split {n : ℕ} (τ : Fin (slots n)) (φ : Bool → ℝ) (K : (Fin (slots n) → Bool) → ℝ)
    (hK : ∀ g c, K (Function.update g τ c) = K g) :
    ∑ g, φ (g τ) * K g =
      (φ false + φ true) * ∑ g ∈ Finset.univ.filter (fun g => g τ = false), K g := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun g => g τ = false)]
  have h1 : ∑ g ∈ Finset.univ.filter (fun g => g τ = false), φ (g τ) * K g =
      φ false * ∑ g ∈ Finset.univ.filter (fun g => g τ = false), K g := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro g hg
    simp only [Finset.mem_filter] at hg
    rw [hg.2]
  have h2 : ∑ g ∈ Finset.univ.filter (fun g => ¬ g τ = false), φ (g τ) * K g =
      φ true * ∑ g ∈ Finset.univ.filter (fun g => g τ = false), K g := by
    rw [Finset.mul_sum]
    symm
    apply Finset.sum_nbij' (fun g => Function.update g τ true) (fun g => Function.update g τ false)
    · intro g hg; simp
    · intro g hg; simp
    · intro g hg
      have hg' : g τ = false := by simpa using hg
      simp [Function.update_idem, hg']
    · intro g hg
      have hg' : g τ = true := by simpa using hg
      simp [Function.update_idem, hg']
    · intro g hg
      simp [hK]
  rw [h1, h2]; ring
theorem wt_split {n : ℕ} (Pb : Prover) (τ : Fin (slots n)) (H : (Fin (slots n) → Bool) → ℝ)
    (hH : ∀ g c, H (Function.update g τ c) = H g) (b : Bool) :
    ∑ g, wt Pb g * ((if g τ = b then 1 else 0) * H g) = q Pb τ b * ∑ g, wt Pb g * H g := by
  set wr : (Fin (slots n) → Bool) → ℝ := fun g => ∏ j ∈ Finset.univ.erase τ, q Pb j (g j)
  have hw : ∀ g, wt Pb g = q Pb τ (g τ) * wr g := by
    intro g; unfold wt; rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ τ)]
  have hwr : ∀ g c, wr (Function.update g τ c) = wr g := by
    intro g c
    apply Finset.prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have hK : ∀ g c, (wr * H) (Function.update g τ c) = (wr * H) g := by
    intro g c; simp [hwr, hH]
  have e1 : ∑ g, wt Pb g * ((if g τ = b then 1 else 0) * H g) =
      ∑ g, (q Pb τ (g τ) * if g τ = b then 1 else 0) * (wr * H) g := by
    apply Finset.sum_congr rfl; intro g _; rw [hw]; simp only [Pi.mul_apply]; ring
  have e2 : ∑ g, wt Pb g * H g = ∑ g, q Pb τ (g τ) * (wr * H) g := by
    apply Finset.sum_congr rfl; intro g _; rw [hw]; simp only [Pi.mul_apply]; ring
  rw [e1, e2, sum_split τ (fun c => q Pb τ c * if c = b then 1 else 0) _ hK,
    sum_split τ (fun c => q Pb τ c) _ hK, q_sum]
  cases b <;> simp
theorem pure_tab_at {n : ℕ} (g : Fin (slots n) → Bool) (t : List Bool) (h : heapIdx t < slots n) :
    pureProver (tab g) t = PMF.pure (g ⟨heapIdx t, h⟩) := by
  unfold pureProver
  rw [bit_tab, dif_pos h]
  cases g ⟨heapIdx t, h⟩ <;> rfl
theorem ident {n : ℕ} (y : Input n) (Pb : Prover) : ∀ (s : Plan n) (t : List Bool),
    t.length + pdepth s ≤ dep n →
      accProb (play y Pb s t) = ∑ g : Fin (slots n) → Bool, wt Pb g * accProb (play y (pureProver (tab g)) s t) := by
  intro s
  induction s with
  | halt b =>
    intro t _
    simp only [play, accProb_pure]
    rw [← Finset.sum_mul, sum_wt, one_mul]
  | query i l r ihl ihr =>
    intro t ht
    simp only [pdepth] at ht
    by_cases hy : y i
    · simp only [play, hy, if_true, accProb_map_addQuery]
      exact ihr t (by omega)
    · have hy' : y i = false := by simpa using hy
      simp only [play, hy', Bool.false_eq_true, if_false, accProb_map_addQuery]
      exact ihl t (by omega)
  | send b s ih =>
    intro t ht
    simp only [pdepth] at ht
    simp only [play, accProb_map_addBit]
    exact ih (t ++ [b]) (by simp; omega)
  | receive l r ihl ihr =>
    intro t ht
    simp only [pdepth] at ht
    have hlt : heapIdx t < slots n := by
      have := (heapIdx_bounds t).2
      unfold slots
      calc heapIdx t < 2 ^ (t.length + 1) := this
        _ ≤ 2 ^ (dep n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    set τ : Fin (slots n) := ⟨heapIdx t, hlt⟩
    simp only [play]
    rw [accProb_bind_bool]
    simp only [Bool.false_eq_true, if_false, if_true, accProb_map_addBit]
    have hq : ∀ c, (Pb t c).toReal = q Pb τ c := by
      intro c; simp only [q, τ, heapPath_heapIdx]
    rw [hq, hq, ihl (t ++ [false]) (by simp; omega), ihr (t ++ [true]) (by simp; omega)]
    have hR : ∀ g : Fin (slots n) → Bool,
        accProb ((pureProver (tab g) t).bind fun b => if b = true then
            (play y (pureProver (tab g)) r (t ++ [true])).map addBit
          else (play y (pureProver (tab g)) l (t ++ [false])).map addBit) =
        (if g τ = false then 1 else 0) * accProb (play y (pureProver (tab g)) l (t ++ [false])) +
        (if g τ = true then 1 else 0) * accProb (play y (pureProver (tab g)) r (t ++ [true])) := by
      intro g
      rw [accProb_bind_bool, pure_tab_at g t hlt]
      simp only [Bool.false_eq_true, if_false, if_true, accProb_map_addBit]
      cases hg : g ⟨heapIdx t, hlt⟩ <;> simp [τ, hg, PMF.pure_apply]
    simp_rw [hR, mul_add, Finset.sum_add_distrib]
    have inv : ∀ (s' : Plan n) (b : Bool) (g : Fin (slots n) → Bool) (c : Bool),
        accProb (play y (pureProver (tab (Function.update g τ c))) s' (t ++ [b])) =
          accProb (play y (pureProver (tab g)) s' (t ++ [b])) := by
      intro s' b g c
      congr 1
      apply play_local
      intro u hu
      have hlen : t.length + 1 ≤ u.length := by
        have := hu.length_le; simpa using this
      have hne : heapIdx u ≠ heapIdx t := by
        have h1 := (heapIdx_bounds u).1
        have h2 := (heapIdx_bounds t).2
        have : 2 ^ (t.length + 1) ≤ 2 ^ u.length := Nat.pow_le_pow_right (by norm_num) hlen
        omega
      unfold pureProver
      congr 2
      rw [bit_tab, bit_tab]
      by_cases hj : heapIdx u < slots n
      · rw [dif_pos hj, dif_pos hj, Function.update_of_ne]
        intro heq; apply hne; simpa [τ] using congrArg Fin.val heq
      · rw [dif_neg hj, dif_neg hj]
    rw [wt_split Pb τ _ (fun g c => inv l false g c) false,
      wt_split Pb τ _ (fun g c => inv r true g c) true]
end Kuhn
open Kuhn in
theorem _root_.solution {n : ℕ} (ν : PMF (Plan n)) (hν : ∀ s ∈ ν.support, pdepth s ≤ dep n)
    (y : Input n) (Pb : Prover) : ∃ P < 2 ^ slots n,
      ∑' s, (ν s).toReal * accProb (play y Pb s []) ≤
        ∑' s, (ν s).toReal * accProb (play y (pureProver P) s []) := by
  classical
  set X : (Fin (slots n) → Bool) → ℝ :=
    fun g => ∑' s, (ν s).toReal * accProb (play y (pureProver (tab g)) s [])
  obtain ⟨g0, -, hg0⟩ := Finset.exists_max_image Finset.univ X
    ⟨fun _ => false, Finset.mem_univ _⟩
  refine ⟨tab g0, tab_lt g0, ?_⟩
  have hsν : Summable (fun s => (ν s).toReal) :=
    ENNReal.summable_toReal (by rw [PMF.tsum_coe]; exact ENNReal.one_ne_top)
  have hsum : ∀ g : Fin (slots n) → Bool, Summable
      (fun s => wt Pb g * ((ν s).toReal * accProb (play y (pureProver (tab g)) s []))) := by
    intro g
    refine Summable.of_nonneg_of_le (fun s => ?_) (fun s => ?_) (hsν.mul_left (wt Pb g))
    · exact mul_nonneg (wt_nonneg _ _) (mul_nonneg ENNReal.toReal_nonneg (accProb_nonneg _))
    · apply mul_le_mul_of_nonneg_left _ (wt_nonneg _ _)
      calc (ν s).toReal * accProb _ ≤ (ν s).toReal * 1 :=
            mul_le_mul_of_nonneg_left (accProb_le_one _) ENNReal.toReal_nonneg
        _ = _ := mul_one _
  calc ∑' s, (ν s).toReal * accProb (play y Pb s [])
      = ∑' s, ∑ g, wt Pb g * ((ν s).toReal * accProb (play y (pureProver (tab g)) s [])) := by
        apply tsum_congr
        intro s
        by_cases hs : s ∈ ν.support
        · rw [ident y Pb s [] (by simpa using hν s hs), Finset.mul_sum]
          apply Finset.sum_congr rfl; intro g _; ring
        · have h0 : ν s = 0 := by simpa [PMF.mem_support_iff] using hs
          simp [h0]
    _ = ∑ g, ∑' s, wt Pb g * ((ν s).toReal * accProb (play y (pureProver (tab g)) s [])) :=
        Summable.tsum_finsetSum (fun g _ => hsum g)
    _ = ∑ g, wt Pb g * X g := by
        apply Finset.sum_congr rfl; intro g _; rw [tsum_mul_left]
    _ ≤ ∑ g, wt Pb g * X g0 := by
        apply Finset.sum_le_sum; intro g _
        exact mul_le_mul_of_nonneg_left (hg0 g (Finset.mem_univ _)) (wt_nonneg _ _)
    _ = X g0 := by rw [← Finset.sum_mul, sum_wt, one_mul]
end IPPComplexities.Unconditional.Diag
