-- Prove2me | solution 1 for MetricTesting.Characterization.canonical_rejection_le_submatrix
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T14:52:45.645179+00:00
-- url     : https://prove2.me/submissions/8bb64cd2-c2c3-40ff-a8ff-b5509e348389

import Definitions.hex_0c.hex_54.Def_MetricTesting_Characterization_moduli
import Definitions.hex_a1.hex_6a.Def_MetricTesting_Characterization_sampling
import Theorems.hex_6c.hex_44.Thm_MetricTesting_Characterization_lazy_permutation_coupling

set_option autoImplicit false

noncomputable section

open MeasureTheory MetricTesting.Characterization

attribute [local instance] Classical.propDecidable Classical.decEq

namespace CRS

theorem length_eraseDups_le {α : Type} [BEq α] (l : List α) :
    l.eraseDups.length ≤ l.length := by
  induction h : l.length using Nat.strong_induction_on generalizing l with
  | _ m ih =>
    match l with
    | [] => simp
    | a :: as =>
      rw [List.eraseDups_cons]
      simp only [List.length_cons] at h ⊢
      have h1 := List.length_filter_le (fun b => !b == a) as
      have h2 := ih _ (by omega) (as.filter fun b => !b == a) rfl
      omega

theorem length_flatMap_two {β γ : Type} (g : β → List γ) (hg : ∀ p, (g p).length = 2) :
    ∀ h : List β, (h.flatMap g).length = 2 * h.length
  | [] => by simp
  | p :: h => by
      rw [List.flatMap_cons, List.length_append, hg, length_flatMap_two g hg h]
      simp only [List.length_cons]; ring

theorem touched_length_le {Λ : Set NNReal} {n : ℕ} (h : History Λ n) :
    (touched h).length ≤ 2 * h.length := by
  unfold touched
  refine le_trans (length_eraseDups_le _) (le_of_eq ?_)
  apply length_flatMap_two
  intro p
  simp [Finset.length_sort, p.1.2]

theorem run_len_succ {Λ : Set NNReal} {n : ℕ} (T : DecisionTree Λ n)
    (O : History Λ n → Edge n → Λ) (t : ℕ) :
    (run T O t).history.length ≤ (run T O (t+1)).history.length := by
  rw [run]
  split
  · exact le_rfl
  · split <;> simp

theorem run_absorb {Λ : Set NNReal} {n : ℕ} (T : DecisionTree Λ n)
    (O : History Λ n → Edge n → Λ) (t : ℕ) (b : Bool)
    (hb : (run T O t).decision = some b) :
    run T O (t+1) = run T O t := by
  rw [run]
  simp only [hb]

theorem run_stable {Λ : Set NNReal} {n : ℕ} (T : DecisionTree Λ n)
    (O : History Λ n → Edge n → Λ) (t₀ : ℕ)
    (hd : (run T O t₀).decision.isSome) :
    ∀ t, t₀ ≤ t → run T O t = run T O t₀ := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => rfl
  | succ t _ ih =>
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hd
    rw [run_absorb T O t b (by rw [ih]; exact hb), ih]

theorem run_len_mono {Λ : Set NNReal} {n : ℕ} (T : DecisionTree Λ n)
    (O : History Λ n → Edge n → Λ) : Monotone fun t => (run T O t).history.length :=
  monotone_nat_of_le_succ (run_len_succ T O)

theorem touches_of_stops {Λ : Set NNReal} {n : ℕ} (T : DecisionTree Λ n) (q r : ℕ)
    (hqr : 2 * q ≤ r)
    (hT : ∀ D : Array Λ n, (run T (fun _ => D) (q+1)).decision.isSome ∧
      (run T (fun _ => D) (q+1)).history.length ≤ q) :
    TouchesAtMost T r := by
  intro D t
  refine le_trans (touched_length_le _) ?_
  have hlen : (run T (fun _ => D) t).history.length ≤ q := by
    rcases le_total t (q+1) with h | h
    · exact le_trans (run_len_mono T _ h) (hT D).2
    · rw [run_stable T _ (q+1) (hT D).1 t h]; exact (hT D).2
  omega

theorem restrict_restrict {Λ : Set NNReal} {m r n : ℕ} (B : Array Λ n)
    (h : Fin r ↪ Fin n) (g : Fin m ↪ Fin r) :
    restrictArray (restrictArray B h) g = restrictArray B (g.trans h) := by
  funext e
  simp only [restrictArray]
  congr 1
  apply Subtype.ext
  simp [edgeMap, Finset.map_map]

theorem valid_perm (F : LocalData) {n : ℕ} (B : Array F.values n) (hB : Valid F B)
    (σ : Equiv.Perm (Fin n)) : Valid F (restrictArray B σ.toEmbedding) := by
  intro g
  rw [restrict_restrict]
  exact hB _

/-- Exposure indices that fall within the first `r` positions. -/
def lazyIdx {Λ : Set NNReal} {n : ℕ} (r : ℕ) (h : History Λ n) (e : Edge n) : List (Fin r) :=
  (e.1.sort (· ≤ ·)).filterMap fun v =>
    if hv : (exposure h e).idxOf v < r then some ⟨_, hv⟩ else none

theorem lazyOracle_eq {Λ : Set NNReal} (hΛ : Λ.Nonempty) {r n : ℕ}
    (D : Array Λ n) (f : Fin r ↪ Fin n) (h : History Λ n) (e : Edge n) :
    lazyOracle hΛ D f h e =
      if hc : (lazyIdx r h e).toFinset.card = 2 then
        restrictArray D f ⟨(lazyIdx r h e).toFinset, hc⟩
      else defaultValue Λ hΛ := by
  have himg : ((e.1.sort (· ≤ ·)).filterMap fun v =>
      (List.ofFn f)[(exposure h e).idxOf v]?) = (lazyIdx r h e).map f := by
    rw [lazyIdx, List.map_filterMap]
    apply List.filterMap_congr
    intro v _
    rw [List.getElem?_ofFn]
    split_ifs <;> rfl
  have hfin : ((lazyIdx r h e).map f).toFinset = (lazyIdx r h e).toFinset.map f := by
    ext x; simp
  have hcard : ((lazyIdx r h e).map f).toFinset.card = (lazyIdx r h e).toFinset.card := by
    rw [hfin, Finset.card_map]
  unfold lazyOracle
  simp only [himg]
  by_cases hc : (lazyIdx r h e).toFinset.card = 2
  · rw [dif_pos (hcard.trans hc), dif_pos hc]
    simp only [restrictArray, edgeMap]
    congr 1
    exact Subtype.ext hfin
  · rw [dif_neg (by rw [hcard]; exact hc), dif_neg hc]

theorem lazyOracle_congr {Λ : Set NNReal} (hΛ : Λ.Nonempty) {r n : ℕ}
    (D B : Array Λ n) (f g : Fin r ↪ Fin n)
    (hfg : restrictArray B g = restrictArray D f) :
    lazyOracle hΛ D f = lazyOracle hΛ B g := by
  funext h e
  rw [lazyOracle_eq, lazyOracle_eq, hfg]

theorem decision_eq_of_trace {Λ : Set NNReal} {n : ℕ} (T : DecisionTree Λ n)
    (O₁ O₂ : History Λ n → Edge n → Λ) (h : trace T O₁ = trace T O₂) (t : ℕ) :
    (run T O₁ t).decision = (run T O₂ t).decision := by
  have := congrArg Prod.snd (congrFun h t)
  simpa [trace] using this

end CRS

open CRS in
theorem solution (F : LocalData) (hext : Extendable F)
    (ε : ℝ) (q n : ℕ) (hn : max F.k (2*q) ≤ n) (A : RandomTree F.values n)
    (hA : IsTester F ε q A) (D : Array F.values n) :
    symmetrizedRejection F A q D ≤ submatrixRejection F (max F.k (2*q)) D := by
  set r := max F.k (2*q) with hr
  have hkr : F.k ≤ r := le_max_left _ _
  have hn1 : 1 ≤ n := le_trans (le_trans (by omega : 1 ≤ 2) F.arity) (le_trans hkr hn)
  obtain ⟨hstop, hmeasEv, hcomp, -⟩ := hA
  have hTouch : ∀ ω, TouchesAtMost (A.rule ω) r := fun ω =>
    touches_of_stops (A.rule ω) q r (le_max_right _ _) (fun D' => hstop D' ω)
  have hΛ := F.values_nonempty
  set μ := A.law
  -- rejection of a valid input is null
  have hrejnull : ∀ V : Array F.values n, Valid F V → μ (rejectEvent A q V) = 0 := by
    intro V hV
    have h1 := hcomp V hV
    have hc : μ (acceptEvent A q V)ᶜ = 0 :=
      (prob_compl_eq_zero_iff (hmeasEv V).1).mpr h1
    refine measure_mono_null ?_ hc
    intro ω hω hω'
    simp only [rejectEvent, acceptEvent, Set.mem_ofPred_eq] at hω hω'
    rw [hω] at hω'
    exact absurd hω' (by simp)
  -- null sets covering lazy rejections
  have hnull : ∀ f : Fin r ↪ Fin n, ∃ N : Set A.Seed, MeasurableSet N ∧
      μ N ≤ (if Valid F (restrictArray D f) then 0 else 1) ∧
      ∀ ω, (run (A.rule ω) (lazyOracle hΛ D f) (q+1)).decision = some false → ω ∈ N := by
    intro f
    by_cases hv : Valid F (restrictArray D f)
    · obtain ⟨B, hB, ι, hι⟩ := hext r n hkr hn _ hv
      refine ⟨⋃ σ : Equiv.Perm (Fin n), rejectEvent A q (restrictArray B σ.toEmbedding),
        MeasurableSet.iUnion fun σ => (hmeasEv _).2, ?_, ?_⟩
      · rw [if_pos hv, nonpos_iff_eq_zero]
        exact measure_iUnion_null fun σ => hrejnull _ (valid_perm F B hB σ)
      · intro ω hω
        rw [lazyOracle_congr hΛ D B f ι hι] at hω
        obtain ⟨-, w, -, hcol, hw⟩ :=
          lazy_permutation_coupling F.values hΛ n r hn1 hn (A.rule ω) (hTouch ω) B
        have hne : ∑ σ, w σ ι ≠ 0 := by
          rw [hcol ι]; exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
        obtain ⟨σ, -, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
        have htr := (hw σ ι hσ).2
        refine Set.mem_iUnion.mpr ⟨σ, ?_⟩
        show (run (A.rule ω) (fun _ => restrictArray B σ.toEmbedding) (q+1)).decision = some false
        rw [decision_eq_of_trace _ _ _ htr]
        exact hω
    · exact ⟨Set.univ, MeasurableSet.univ, by simp [if_neg hv], fun _ _ => trivial⟩
  choose N hNm hNμ hNcov using hnull
  set P : ENNReal := (Fintype.card (Equiv.Perm (Fin n)) : ENNReal)
  set E : ENNReal := (Fintype.card (Fin r ↪ Fin n) : ENNReal)
  let R : Equiv.Perm (Fin n) → Set A.Seed := fun σ => rejectEvent A q (restrictArray D σ.toEmbedding)
  -- pointwise comparison
  have hpt : ∀ ω, ∑ σ, (R σ).indicator (fun _ => P⁻¹) ω ≤
      ∑ f, (N f).indicator (fun _ => E⁻¹) ω := by
    intro ω
    obtain ⟨-, w, hrow, hcol, hw⟩ :=
      lazy_permutation_coupling F.values hΛ n r hn1 hn (A.rule ω) (hTouch ω) D
    let lz : (Fin r ↪ Fin n) → ENNReal := fun f =>
      if (run (A.rule ω) (lazyOracle hΛ D f) (q+1)).decision = some false then 1 else 0
    calc ∑ σ, (R σ).indicator (fun _ => P⁻¹) ω
        = ∑ σ, ∑ f, w σ f * (if ω ∈ R σ then 1 else 0) := by
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [← Finset.sum_mul, hrow σ, Set.indicator_apply]
          split_ifs <;> simp [P]
      _ = ∑ σ, ∑ f, w σ f * lz f := by
          refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun f _ => ?_
          by_cases hz : w σ f = 0
          · simp [hz]
          · have htr := (hw σ f hz).2
            have hdec := decision_eq_of_trace (A.rule ω) _ _ htr (q+1)
            have hiff : ω ∈ R σ ↔
                (run (A.rule ω) (lazyOracle hΛ D f) (q+1)).decision = some false := by
              show (run (A.rule ω) (fun _ => restrictArray D σ.toEmbedding) (q+1)).decision
                = some false ↔ _
              rw [hdec]
            simp only [lz]
            congr 1
            exact if_congr hiff rfl rfl
      _ = ∑ f, (∑ σ, w σ f) * lz f := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun f _ => (Finset.sum_mul _ _ _).symm
      _ = ∑ f, E⁻¹ * lz f := by
          exact Finset.sum_congr rfl fun f _ => by rw [hcol f]
      _ ≤ ∑ f, (N f).indicator (fun _ => E⁻¹) ω := by
          refine Finset.sum_le_sum fun f _ => ?_
          simp only [lz]
          split_ifs with h1
          · rw [Set.indicator_of_mem (hNcov f ω h1)]; simp
          · simp
  have hRm : ∀ σ, MeasurableSet (R σ) := fun σ => (hmeasEv _).2
  calc symmetrizedRejection F A q D
      = ∑ σ, P⁻¹ * μ (R σ) := by
        simp only [symmetrizedRejection, uniformAverage]
        rw [ENNReal.div_eq_inv_mul, Finset.mul_sum]
    _ = ∫⁻ ω, ∑ σ, (R σ).indicator (fun _ => P⁻¹) ω ∂μ := by
        rw [lintegral_finsetSum _ fun σ _ => (measurable_const.indicator (hRm σ))]
        exact Finset.sum_congr rfl fun σ _ => (lintegral_indicator_const (hRm σ) _).symm
    _ ≤ ∫⁻ ω, ∑ f, (N f).indicator (fun _ => E⁻¹) ω ∂μ := lintegral_mono hpt
    _ = ∑ f, E⁻¹ * μ (N f) := by
        rw [lintegral_finsetSum _ fun f _ => (measurable_const.indicator (hNm f))]
        exact Finset.sum_congr rfl fun f _ => lintegral_indicator_const (hNm f) _
    _ ≤ ∑ f : Fin r ↪ Fin n, E⁻¹ * (if Valid F (restrictArray D f) then 0 else 1) :=
        Finset.sum_le_sum fun f _ => by gcongr; exact hNμ f
    _ = submatrixRejection F r D := by
        simp only [submatrixRejection, uniformAverage]
        rw [ENNReal.div_eq_inv_mul, Finset.mul_sum]
