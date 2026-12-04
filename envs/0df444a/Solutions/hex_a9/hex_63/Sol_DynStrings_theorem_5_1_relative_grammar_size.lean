-- Prove2me | solution 1 for DynStrings.theorem_5_1_relative_grammar_size
-- status  : ACCEPTED   (prove)
-- author  : @ajhconway
-- created : 2026-12-03T17:29:05.923159+00:00
-- url     : https://prove2.me/submissions/a5375ef6-33f5-4df6-bd9e-f86a84c40710

import Theorems.hex_87.hex_56.Thm_DynStrings_claim_5_10_mgf
import Theorems.hex_a4.hex_a5.Thm_DynStrings_corollary_5_5_exclusive_symbols

open DynStrings MeasureTheory ProbabilityTheory

section Parse

variable {α : Type}

private theorem mem_unfolding [DecidableEq α] {w : List (StrSym α)} {A : StrSym α} :
    A ∈ StrSym.symsL w ↔ ∃ B ∈ w, A ∈ B.syms := by
  induction w with
  | nil => simp [StrSym.symsL]
  | cons B w ih => simp [StrSym.symsL, ih]

private theorem mem_own_unfolding [DecidableEq α] (A : StrSym α) : A ∈ A.syms := by
  cases A <;> simp [StrSym.syms]

private theorem crMax_le {w : List (StrSym α)} {k : ℕ}
    (h : ∀ A ∈ w, A.cr ≤ k) : StrSym.crMax w ≤ k := by
  induction w with
  | nil => simp [StrSym.crMax]
  | cons A w ih =>
    exact max_le (h A (by simp)) (ih fun B hB => h B (by simp [hB]))

private theorem cuts_increasing (lt : ℕ → StrSym α → StrSym α → Prop)
    (k : ℕ) (w : List (StrSym α)) :
    (cuts lt k w).Pairwise (· < ·) := by
  unfold cuts
  exact List.Pairwise.filter _ List.pairwise_lt_range

private theorem mem_cuts {lt : ℕ → StrSym α → StrSym α → Prop}
    {k : ℕ} {w : List (StrSym α)} {a : ℕ} :
    a ∈ cuts lt k w ↔ a ≤ w.length ∧ IsCut lt k w a := by
  classical
  simp [cuts]

private theorem block_no_interior_cut {lt : ℕ → StrSym α → StrSym α → Prop}
    {k : ℕ} {w : List (StrSym α)} {a b : ℕ} (h : (a, b) ∈ blockIntervals lt k w) :
    b ≤ w.length ∧ ∀ c, a < c → c < b → ¬ IsCut lt k w c := by
  let L := cuts lt k w
  change (a, b) ∈ L.zip L.tail at h
  obtain ⟨j, hj, heq⟩ := List.getElem_of_mem h
  rw [List.getElem_zip, List.getElem_tail] at heq
  have hlen : j + 1 < L.length := by
    simp only [List.length_zip, List.length_tail] at hj
    omega
  have hj' : j < L.length := Nat.lt_of_succ_lt hlen
  have ha : L[j] = a := congrArg Prod.fst heq
  have hb : L[j + 1] = b := (congrArg Prod.snd heq)
  have hbLen : b ≤ w.length := (mem_cuts.mp (hb ▸ List.getElem_mem hlen)).1
  refine ⟨hbLen, ?_⟩
  intro c hac hcb hc
  have hcL : c ∈ L := mem_cuts.mpr ⟨by omega, hc⟩
  obtain ⟨i, hi, heqc⟩ := List.getElem_of_mem hcL
  have hsorted := List.pairwise_iff_getElem.mp (show L.Pairwise (· < ·) from cuts_increasing lt k w)
  rcases lt_trichotomy i j with hij | hij | hij
  · have hca : c < a := calc
      c = L[i] := heqc.symm
      _ < L[j] := hsorted i j hi hj' hij
      _ = a := ha
    exact (not_lt_of_ge hac.le) hca
  · subst i
    exact (lt_irrefl _) (ha.symm.trans heqc ▸ hac)
  · rcases eq_or_lt_of_le (show j + 1 ≤ i by omega) with he | hlt
    · subst i
      exact (lt_irrefl _) (heqc.symm.trans hb ▸ hcb)
    · have hbc : b < c := calc
        b = L[j + 1] := hb.symm
        _ < L[i] := hsorted (j + 1) i hlen hi hlt
        _ = c := heqc
      exact (not_lt_of_ge hcb.le) hbc

private theorem active_in_block {lt : ℕ → StrSym α → StrSym α → Prop}
    {k : ℕ} {w : List (StrSym α)} {a b : ℕ} (h : (a, b) ∈ blockIntervals lt k w)
    (hlen : 2 ≤ b - a) {A : StrSym α} (hA : A ∈ frag w a b) : Active k A := by
  obtain ⟨hb, hcuts⟩ := block_no_interior_cut h
  obtain ⟨i, hi, hval⟩ := List.getElem_of_mem hA
  have hi' : i < b - a := by
    simp only [frag, List.length_take, List.length_drop] at hi
    omega
  have hj : a + i < w.length := by omega
  have hget : w[a + i]? = some A := by
    apply List.getElem?_eq_some_iff.mpr
    exact ⟨hj, by simpa [frag] using hval⟩
  by_contra hp
  by_cases ha : i = 0
  · apply hcuts (a + 1) (by omega) (by omega)
    exact Or.inr (Or.inr ⟨by omega, by omega, Or.inl ⟨A, by simpa [ha] using hget, hp⟩⟩)
  · apply hcuts (a + i) (by omega) (by omega)
    exact Or.inr (Or.inr ⟨by omega, by omega, Or.inr (Or.inl ⟨A, hget, hp⟩)⟩)

private theorem mem_of_mem_frag {w : List (StrSym α)} {a b : ℕ} {A : StrSym α}
    (h : A ∈ frag w a b) : A ∈ w :=
  List.mem_of_mem_drop (List.mem_of_mem_take h)

-- The property is inherited by older symbols in a new symbol's unfolding.
private def CreatedBy (k : ℕ) (A : StrSym α) : Prop :=
    A.cr ≤ k ∧ (A.IsTuple → Even A.cr ∧ 0 < A.cr)

variable [DecidableEq α]

private theorem round_preserves_createdBy (lt : ℕ → StrSym α → StrSym α → Prop)
    (w : List (StrSym α)) (k : ℕ) (hw : ∀ A ∈ StrSym.symsL w, CreatedBy k A) :
    ∀ A ∈ StrSym.symsL (DynStrings.round lt (k + 1) w), CreatedBy (k + 1) A := by
  classical
  have hold (B : StrSym α) (hB : B ∈ w) (A : StrSym α) (hA : A ∈ B.syms) :
      CreatedBy (k + 1) A :=
    let h := hw A (mem_unfolding.mpr ⟨B, hB, hA⟩)
    ⟨h.1.trans (Nat.le_succ k), h.2⟩
  have hcr (A : StrSym α) (hA : A ∈ w) : A.cr < k + 1 :=
    Nat.lt_succ_of_le (hw A (mem_unfolding.mpr ⟨A, hA, mem_own_unfolding A⟩)).1
  intro A hA
  obtain ⟨B, hB, hAB⟩ := mem_unfolding.mp hA
  unfold DynStrings.round at hB
  split at hB
  next hk =>
    obtain ⟨g, hg, hBg⟩ := List.mem_flatMap.mp hB
    have hsub (C : StrSym α) (hC : C ∈ g) : C ∈ w := by
      rw [← List.flatten_splitBy (fun a b : StrSym α => decide (a = b)) w]
      exact List.mem_flatten.mpr ⟨g, hg, hC⟩
    cases g with
    | nil => simp at hBg
    | cons C g =>
      dsimp only at hBg
      split at hBg
      next hc =>
        have hC : C ∈ w := hsub C (by simp)
        simp only [List.mem_singleton] at hBg
        subst B
        rw [StrSym.syms, Finset.mem_insert] at hAB
        rcases hAB with rfl | hAold
        · refine ⟨?_, by simp [StrSym.IsTuple]⟩
          rw [StrSym.cr]
          exact Nat.sInf_le ⟨Nat.odd_iff.mpr hk, hcr C hC, hc.2⟩
        · exact hold C hC A hAold
      next _ => exact hold B (hsub B hBg) A hAB
  next hk =>
    obtain ⟨⟨a, b⟩, hab, hBb⟩ := List.mem_flatMap.mp hB
    dsimp only at hBb
    split at hBb
    next hlen =>
      simp only [List.mem_singleton] at hBb
      subst B
      rw [StrSym.syms, Finset.mem_insert] at hAB
      rcases hAB with rfl | hAold
      · have hev : Even (k + 1) := Nat.even_iff.mpr (by omega)
        have hmax : StrSym.crMax (frag w a b) < k + 1 :=
          Nat.lt_succ_of_le (crMax_le fun C hC =>
            Nat.le_of_lt_succ (hcr C (mem_of_mem_frag hC)))
        have hvalid : k + 1 ∈ {j : ℕ | Even j ∧ StrSym.crMax (frag w a b) < j ∧
            ∀ C ∈ frag w a b, Active j C} :=
          ⟨hev, hmax, fun _ hC => active_in_block hab hlen hC⟩
        have hmin := Nat.sInf_mem ⟨k + 1, hvalid⟩
        exact ⟨Nat.sInf_le hvalid, fun _ => ⟨hmin.1, Nat.zero_lt_of_lt hmin.2.1⟩⟩
      · obtain ⟨C, hC, hAC⟩ := mem_unfolding.mp hAold
        exact hold C (mem_of_mem_frag hC) A hAC
    next _ => exact hold B (mem_of_mem_frag hBb) A hAB

private theorem level_createdBy (lt : ℕ → StrSym α → StrSym α → Prop)
    (X : List α) (k : ℕ) : ∀ A ∈ StrSym.symsL (level lt X k), CreatedBy k A := by
  induction k with
  | zero =>
    intro A hA
    obtain ⟨B, hB, hAB⟩ := mem_unfolding.mp hA
    rw [level] at hB
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hB
    simp only [StrSym.syms, Finset.mem_singleton] at hAB
    subst A
    simp [CreatedBy, StrSym.cr, StrSym.IsTuple]
  | succ k ih => exact round_preserves_createdBy lt (level lt X k) k ih

private theorem grammar_arity (lt : ℕ → StrSym α → StrSym α → Prop)
    (X : List α) (𝒞 : Multiset (List α)) :
    Grel lt X 𝒞 = (excl lt X 𝒞).card + Vtot lt X 𝒞 := by
  classical
  let E := excl lt X 𝒞
  let U := E.filter StrSym.IsTuple
  let K := Kset X.length
  let idx (A : StrSym α) := A.cr - 1
  have hmaps : ∀ A ∈ U, idx A ∈ K := by
    intro A hA
    have hmem := Finset.mem_filter.mp hA
    have hgram : A ∈ grammar lt X := (Finset.mem_filter.mp hmem.1).1
    have hcr := level_createdBy lt X (kappa X.length) A hgram
    obtain ⟨heven, hpos⟩ := hcr.2 hmem.2
    have hodd : Odd (idx A) := Nat.odd_iff.mpr (by
      have hmod := Nat.even_iff.mp heven
      dsimp [idx]
      omega)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
      dsimp [idx]
      have hle := hcr.1
      omega), hodd⟩
  have hfib (k : ℕ) : U.filter (fun A => idx A = k) = Uset lt X 𝒞 k := by
    ext A
    simp only [U, E, idx, Uset, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hE, htuple⟩, hk⟩
      have hgram : A ∈ grammar lt X := (Finset.mem_filter.mp hE).1
      have hpos := ((level_createdBy lt X (kappa X.length) A hgram).2 htuple).2
      exact ⟨hE, htuple, by omega⟩
    · rintro ⟨hE, htuple, hk⟩
      exact ⟨⟨hE, htuple⟩, by omega⟩
  -- Group the exclusive tuples by the odd level immediately before their creation.
  have hv : Vtot lt X 𝒞 = ∑ A ∈ U, A.deg := by
    unfold Vtot Vlev
    change (∑ k ∈ K, ∑ A ∈ Uset lt X 𝒞 k, A.deg) = _
    simp_rw [← hfib]
    exact Finset.sum_fiberwise_of_maps_to hmaps StrSym.deg
  rw [hv]
  unfold Grel
  rw [Finset.sum_add_distrib]
  change (∑ _A ∈ E, 1) + ∑ A ∈ E, A.deg = E.card + ∑ A ∈ U, A.deg
  rw [Finset.sum_const, smul_eq_mul, mul_one]
  congr 1
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro A hA hnot
  have hnottuple : ¬ A.IsTuple := fun h => hnot (Finset.mem_filter.mpr ⟨hA, h⟩)
  cases A <;> simp_all [StrSym.deg, StrSym.IsTuple]

end Parse

private theorem novelty_pos {α : Type} [DecidableEq α] (X : List α)
    (𝒞 : Multiset (List α)) : 0 < Lam X 𝒞 := by
  unfold Lam
  apply Finset.sum_pos'
  · intro p _
    positivity
  · exact ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _), by positivity⟩

private theorem complexity_nonneg {α : Type} [DecidableEq α] (X : List α)
    (𝒞 : Multiset (List α)) : 0 ≤ deltaRel X 𝒞 := by
  have h := Finset.le_sup' (s := Finset.Icc 1 (max 1 X.length))
    (fun m => (enov m X 𝒞 : ℝ) / m)
    (b := 1) (Finset.mem_Icc.mpr ⟨le_rfl, le_max_left _ _⟩)
  exact (by positivity : 0 ≤ (enov 1 X 𝒞 : ℝ) / (1 : ℕ)).trans h

private theorem mgf_one_le {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {V : Ω → ℝ} (hV : ∀ ω, 0 ≤ V ω)
    {ν : ℝ} (hν : 0 ≤ ν) (hi : Integrable (fun ω => Real.exp (ν * V ω)) μ) :
    1 ≤ mgf V μ ν := by
  have h := integral_mono (integrable_const (1 : ℝ)) hi
    (fun ω => Real.one_le_exp (mul_nonneg hν (hV ω)))
  simpa [mgf] using h

private theorem enlarge_mgf_constant {a B ν Λ γ : ℝ} (ha : 0 ≤ a) (hab : a ≤ B)
    (hν : 0 ≤ ν) (hΛ : 0 < Λ) (hγ : 0 < γ) :
    a * ν * Λ + a * (Λ / γ) * (Real.exp (a * ν * γ) - 1) ≤
      B * ν * Λ + B * (Λ / γ) * (Real.exp (B * ν * γ) - 1) := by
  have hB : 0 ≤ B := ha.trans hab
  have he : Real.exp (a * ν * γ) - 1 ≤ Real.exp (B * ν * γ) - 1 := by
    gcongr
  have he₀ : 0 ≤ Real.exp (a * ν * γ) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp (by positivity))
  exact add_le_add
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hab hν) hΛ.le)
    (mul_le_mul (mul_le_mul_of_nonneg_right hab (by positivity)) he he₀ (by positivity))

private theorem two_log_lower : (1 : ℝ) / 2 ≤ Real.log 2 := by
  linarith [Real.log_two_gt_d9]

private theorem relative_tail {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (G V : Ω → ℝ) {E B Λ γ T : ℝ}
    (hB : 1 ≤ B) (hΛ : 0 < Λ) (hγ : 0 < γ)
    (hG : ∀ ω, G ω ≤ E * Λ + V ω)
    (hmgf : ∀ ν : ℝ, 0 ≤ ν →
      Integrable (fun ω => Real.exp (ν * V ω)) μ ∧
      Real.log (mgf V μ ν) ≤
        B * ν * Λ + B * (Λ / γ) * (Real.exp (B * ν * γ) - 1))
    (hTE : (2 * E) * Λ ≤ T) (hTK : (16 * B ^ 2) ^ 2 * Λ ≤ T) :
    μ {ω | T < G ω} ≤ ENNReal.ofReal
      (Real.exp (-(Real.log 2 / (8 * B) * (T / γ) * Real.logb 2 (T / Λ)))) := by
  let K := 16 * B ^ 2
  let q := T / (K * Λ)
  let l := Real.log q
  let ν := l / (B * γ)
  have hBpos : 0 < B := zero_lt_one.trans_le hB
  have hKpos : 0 < K := by dsimp [K]; positivity
  have hK₁₆ : 16 ≤ K := by
    dsimp [K]
    have h := one_le_pow₀ hB (n := 2)
    linarith
  have hKB : 8 * B ≤ K := by
    dsimp [K]
    nlinarith only [hB, mul_nonneg hBpos.le (sub_nonneg.mpr hB)]
  have hKsq : K ≤ K ^ 2 := by
    nlinarith only [mul_nonneg hKpos.le (show 0 ≤ K - 1 by linarith)]
  have hTpos : 0 < T := (mul_pos (pow_pos hKpos _) hΛ).trans_le hTK
  have hq : K ≤ q := (le_div_iff₀ (by positivity)).2 (by
    change _ ≤ T
    rw [← mul_assoc, ← pow_two]
    exact hTK)
  have hqpos : 0 < q := hKpos.trans_le hq
  have hl : 1 / 2 ≤ l :=
    two_log_lower.trans (Real.log_le_log (by norm_num) (by linarith))
  have hlpos : 0 < l := by linarith
  have hν : 0 ≤ ν := by dsimp [ν]; positivity
  have hcancel : B * ν * γ = l := by dsimp [ν]; field_simp
  have hT8 : (8 * B) * Λ ≤ T :=
    (mul_le_mul_of_nonneg_right (hKB.trans hKsq) hΛ.le).trans hTK
  -- Each positive term in the logarithmic moment bound uses at most one eighth of νT.
  have hsmall₁ : B * ν * Λ ≤ ν * T / 8 := by
    nlinarith only [mul_le_mul_of_nonneg_left hT8 hν]
  have hrate : T / γ ≤ 2 * B * (ν * T) := calc
    _ = (1 / 2 : ℝ) * (2 * T / γ) := by ring
    _ ≤ l * (2 * T / γ) := mul_le_mul_of_nonneg_right hl (by positivity)
    _ = _ := by rw [← hcancel]; ring_nf; field_simp
  have hsmall₂ : B * (Λ / γ) * (Real.exp (B * ν * γ) - 1) ≤ ν * T / 8 := calc
    _ = B * (Λ / γ) * (q - 1) := by rw [hcancel, Real.exp_log hqpos]
    _ ≤ B * (Λ / γ) * q := by gcongr; linarith
    _ = (T / γ) / (16 * B) := by dsimp [q, K]; field_simp
    _ ≤ (2 * B * (ν * T)) / (16 * B) :=
      div_le_div_of_nonneg_right hrate (by positivity)
    _ = _ := by field_simp; ring
  have hlogscale : Real.log (T / Λ) / 2 ≤ l := by
    have hq' : K ^ 2 ≤ T / Λ := (le_div_iff₀ hΛ).2 hTK
    have hlogs := Real.log_le_log (pow_pos hKpos 2) hq'
    rw [Real.log_pow] at hlogs
    change _ ≤ Real.log (T / (K * Λ))
    rw [show T / (K * Λ) = (T / Λ) / K by ring, Real.log_div (by positivity) hKpos.ne']
    norm_num at hlogs
    linarith
  have hfinalRate : Real.log 2 / (8 * B) * (T / γ) * Real.logb 2 (T / Λ) ≤ ν * T / 4 :=
    calc
      _ = (Real.log (T / Λ) / 2) * (T / (4 * B * γ)) := by
        unfold Real.logb
        have hlog2 : Real.log 2 ≠ 0 := by linarith [two_log_lower]
        field_simp
        ring
      _ ≤ l * (T / (4 * B * γ)) := mul_le_mul_of_nonneg_right hlogscale (by positivity)
      _ = _ := by dsimp [ν]; ring
  have hsubset : {ω | T < G ω} ⊆ {ω | T / 2 ≤ V ω} := by
    intro ω hω
    change T < G ω at hω
    change T / 2 ≤ V ω
    linarith [hG ω]
  obtain ⟨hi, hm⟩ := hmgf ν hν
  have hmgfpos : 0 < mgf V μ ν := integral_exp_pos hi
  have hmeasure := measure_ge_le_exp_mul_mgf (X := V) (μ := μ) (T / 2) hν hi
  have hreal : μ.real {ω | T / 2 ≤ V ω} ≤ Real.exp
      (-(Real.log 2 / (8 * B) * (T / γ) * Real.logb 2 (T / Λ))) := calc
    _ ≤ Real.exp (-ν * (T / 2)) * mgf V μ ν := hmeasure
    _ = Real.exp (-ν * (T / 2) + Real.log (mgf V μ ν)) := by
      rw [Real.exp_add, Real.exp_log hmgfpos]
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith only [hm, hsmall₁, hsmall₂, hfinalRate])
  exact (measure_mono hsubset).trans
    ((ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ _) (by positivity)).2 hreal)

private theorem lg_one_le (x : ℝ) : 1 ≤ lg x := by
  rw [lg, ← Real.logb_self_eq_one (b := 2) (by norm_num)]
  exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (le_max_left _ _)

private theorem logb_le_four_sqrt {z : ℝ} (hz : 0 < z) :
    Real.logb 2 z ≤ 4 * Real.sqrt z := by
  have hpos : 0 < Real.log 2 := by linarith [two_log_lower]
  unfold Real.logb
  apply (div_le_iff₀ hpos).2
  have hsqrt := Real.sqrt_pos.2 hz
  nlinarith only [Real.log_sqrt hz.le, Real.log_le_sub_one_of_pos hsqrt,
    mul_nonneg hsqrt.le (sub_nonneg.mpr two_log_lower)]

private theorem confidence_threshold {M Λ γ s : ℝ}
    (hM : 4 ≤ M) (hΛ : 0 < Λ) (hγ : 0 < γ) (hs : 0 ≤ s) :
    let z := γ * s / Λ
    let T := M * (Λ + γ * s / lg z)
    M * Λ ≤ T ∧ M / 2 * s ≤ (T / γ) * Real.logb 2 (T / Λ) := by
  dsimp only
  let z := γ * s / Λ
  let T := M * (Λ + γ * s / lg z)
  change M * Λ ≤ T ∧ M / 2 * s ≤ (T / γ) * Real.logb 2 (T / Λ)
  have hMpos : 0 < M := by linarith
  have hlg : 0 < lg z := zero_lt_one.trans_le (lg_one_le z)
  have hT : M * Λ ≤ T :=
    mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (div_nonneg (mul_nonneg hγ.le hs) hlg.le)) hMpos.le
  have hpart : M * (γ * s / lg z) ≤ T :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hΛ.le) hMpos.le
  have hratio : M ≤ T / Λ := (le_div_iff₀ hΛ).2 hT
  have hlog : 1 ≤ Real.logb 2 (T / Λ) := by
    rw [← Real.logb_self_eq_one (b := 2) (by norm_num)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by linarith)
  refine ⟨hT, ?_⟩
  by_cases hz : z ≤ 2
  · have hzs : s / 2 ≤ Λ / γ := by
      apply (le_div_iff₀ hγ).2
      nlinarith only [(div_le_iff₀ hΛ).1 hz]
    calc
      M / 2 * s = M * (s / 2) := by ring
      _ ≤ M * (Λ / γ) := mul_le_mul_of_nonneg_left hzs hMpos.le
      _ = (M * Λ) / γ := by ring
      _ ≤ T / γ := div_le_div_of_nonneg_right hT hγ.le
      _ ≤ (T / γ) * Real.logb 2 (T / Λ) := le_mul_of_one_le_right (by positivity) hlog
  · have hz₂ : 2 ≤ z := (lt_of_not_ge hz).le
    have hzpos : 0 < z := by linarith
    have hsqrt : 0 < Real.sqrt z := Real.sqrt_pos.2 hzpos
    have hlg_eq : lg z = Real.logb 2 z := by rw [lg, max_eq_right hz₂]
    have hroot_ratio : Real.sqrt z ≤ T / Λ := calc
      _ ≤ M * z / lg z := by
        apply (le_div_iff₀ hlg).2
        calc
          _ ≤ Real.sqrt z * (4 * Real.sqrt z) :=
            mul_le_mul_of_nonneg_left (hlg_eq ▸ logb_le_four_sqrt hzpos) hsqrt.le
          _ = 4 * z := by rw [mul_comm (Real.sqrt z), mul_assoc, ← pow_two, Real.sq_sqrt hzpos.le]
          _ ≤ M * z := mul_le_mul_of_nonneg_right hM hzpos.le
      _ ≤ T / Λ := by
        exact (show M * z / lg z = (M * (γ * s / lg z)) / Λ by dsimp [z]; ring).trans_le
          (div_le_div_of_nonneg_right hpart hΛ.le)
    have hscaled : M * s / lg z ≤ T / γ := by
      apply (le_div_iff₀ hγ).2
      calc
        _ = M * (γ * s / lg z) := by ring
        _ ≤ T := hpart
    have hlogroot : lg z / 2 ≤ Real.logb 2 (T / Λ) := calc
      _ = Real.logb 2 (Real.sqrt z) := by rw [hlg_eq]; simp only [Real.logb, Real.log_sqrt hzpos.le]; ring
      _ ≤ _ := Real.logb_le_logb_of_le (by norm_num) hsqrt hroot_ratio
    calc
      M / 2 * s = (M * s / lg z) * (lg z / 2) := by field_simp
      _ ≤ (T / γ) * Real.logb 2 (T / Λ) :=
        mul_le_mul hscaled hlogroot (by positivity) (by positivity)

theorem solution :
    ∃ C c C' : ℝ, 0 < C ∧ 0 < c ∧ 0 < C' ∧
      ∀ (α : Type) [DecidableEq α] (X : List α) (𝒞 : Multiset (List α)) (Ω : Type)
        [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (ord : ℕ → Ω → StrSym α → StrSym α → Prop), X ≠ [] → IsRandomOrders μ ord →
        (∀ T : ℝ, C * Lam X 𝒞 ≤ T →
          μ {ω | T < (Grel (fun k => ord k ω) X 𝒞 : ℝ)} ≤
            ENNReal.ofReal
              (Real.exp (-(c * (T / (1 + deltaRel X 𝒞)) * Real.logb 2 (T / Lam X 𝒞))))) ∧
        (∀ ε : ℝ, 0 < ε → ε < 1 →
          μ {ω | C' * (Lam X 𝒞 + (1 + deltaRel X 𝒞) * Real.logb 2 (1 / ε) /
              lg ((1 + deltaRel X 𝒞) * Real.logb 2 (1 / ε) / Lam X 𝒞)) <
              (Grel (fun k => ord k ω) X 𝒞 : ℝ)} ≤ ENNReal.ofReal ε) := by
  obtain ⟨a, ha⟩ := claim_5_10_mgf
  obtain ⟨E, hE, hcount⟩ := corollary_5_5_exclusive_symbols
  let B := max 1 a
  let C := max (2 * E) ((16 * B ^ 2) ^ 2)
  let c := Real.log 2 / (8 * B)
  let M := max (max C 4) (2 * Real.log 2 / c)
  have hB : 1 ≤ B := le_max_left _ _
  have hBpos : 0 < B := zero_lt_one.trans_le hB
  have hlog2 : 0 < Real.log 2 := by linarith [two_log_lower]
  have hc : 0 < c := by dsimp [c]; positivity
  have hC : 0 < C := (show 0 < 2 * E by positivity).trans_le (le_max_left _ _)
  have hMC : C ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have hM4 : 4 ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  have hMlog : 2 * Real.log 2 / c ≤ M := le_max_right _ _
  refine ⟨C, c, M, hC, hc, hC.trans_le hMC, ?_⟩
  intro α _ X 𝒞 Ω _ μ _ ord hX hord
  let Λ := Lam X 𝒞
  let γ := 1 + deltaRel X 𝒞
  let G (ω : Ω) : ℝ := Grel (fun k => ord k ω) X 𝒞
  let V (ω : Ω) : ℝ := Vtot (fun k => ord k ω) X 𝒞
  have hΛ : 0 < Λ := novelty_pos X 𝒞
  have hγ : 0 < γ := by dsimp [γ]; linarith [complexity_nonneg X 𝒞]
  have hG (ω : Ω) : G ω ≤ E * Λ + V ω := by
    have h := hcount α X 𝒞 (fun k => ord k ω) (hord.family ω)
    dsimp [G, V, Λ]
    rw [grammar_arity, Nat.cast_add]
    gcongr
  have hV (ω : Ω) : 0 ≤ V ω := by dsimp [V]; positivity
  have hraw (ν : ℝ) (hν : 0 ≤ ν) :
      Integrable (fun ω => Real.exp (ν * V ω)) μ ∧
      Real.log (mgf V μ ν) ≤
        a * ν * Λ + a * (Λ / γ) * (Real.exp (a * ν * γ) - 1) :=
    ha α X 𝒞 Ω μ ord hX hord ν hν
  have ha₀ : 0 ≤ a := by
    by_contra! hneg
    obtain ⟨hi, hbound⟩ := hraw (1 / γ) (by positivity)
    have hnonneg : 0 ≤ Real.log (mgf V μ (1 / γ)) :=
      Real.log_nonneg (mgf_one_le μ hV (by positivity) hi)
    have heq : a * (1 / γ) * Λ + a * (Λ / γ) * (Real.exp (a * (1 / γ) * γ) - 1)
        = a * (Λ / γ) * Real.exp a := by
      rw [show a * (1 / γ) * γ = a by field_simp]
      ring
    have hnegative : a * (Λ / γ) * Real.exp a < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hneg (by positivity)) (Real.exp_pos _)
    rw [heq] at hbound
    exact (not_lt_of_ge (hnonneg.trans hbound)) hnegative
  have hmgf (ν : ℝ) (hν : 0 ≤ ν) :
      Integrable (fun ω => Real.exp (ν * V ω)) μ ∧
      Real.log (mgf V μ ν) ≤
        B * ν * Λ + B * (Λ / γ) * (Real.exp (B * ν * γ) - 1) :=
    let ⟨hi, hm⟩ := hraw ν hν
    ⟨hi, hm.trans (enlarge_mgf_constant ha₀ (le_max_right _ _) hν hΛ hγ)⟩
  have htail (T : ℝ) (hT : C * Λ ≤ T) :
      μ {ω | T < G ω} ≤ ENNReal.ofReal
        (Real.exp (-(c * (T / γ) * Real.logb 2 (T / Λ)))) :=
    relative_tail μ G V hB hΛ hγ hG hmgf
      ((mul_le_mul_of_nonneg_right (le_max_left _ _) hΛ.le).trans hT)
      ((mul_le_mul_of_nonneg_right (le_max_right _ _) hΛ.le).trans hT)
  refine ⟨htail, ?_⟩
  intro ε hε hε₁
  let s := Real.logb 2 (1 / ε)
  let z := γ * s / Λ
  let T := M * (Λ + γ * s / lg z)
  change μ {ω | T < G ω} ≤ ENNReal.ofReal ε
  have hs : 0 ≤ s := Real.logb_nonneg (by norm_num) ((le_div_iff₀ hε).2 (by simpa using hε₁.le))
  obtain ⟨hT, hr⟩ := confidence_threshold hM4 hΛ hγ hs
  have hTc : C * Λ ≤ T := (mul_le_mul_of_nonneg_right hMC hΛ.le).trans hT
  have hlogε : Real.log 2 * s = -Real.log ε := by
    dsimp [s, Real.logb]
    rw [one_div, Real.log_inv]
    field_simp
  have hconstant : Real.log 2 ≤ c * (M / 2) := by
    have h := (div_le_iff₀ hc).mp hMlog
    linarith only [h]
  have hrate : -Real.log ε ≤ c * (T / γ) * Real.logb 2 (T / Λ) := calc
    _ = Real.log 2 * s := hlogε.symm
    _ ≤ (c * (M / 2)) * s := mul_le_mul_of_nonneg_right hconstant hs
    _ ≤ c * ((T / γ) * Real.logb 2 (T / Λ)) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hr hc.le
    _ = _ := (mul_assoc _ _ _).symm
  exact (htail T hTc).trans (ENNReal.ofReal_le_ofReal (by
    rw [← Real.exp_log hε]
    exact Real.exp_le_exp.mpr (by linarith only [hrate])))
