-- Prove2me | solution 1 for ExplainInfoDesign.pooling_to_bipooling_1d
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:38:58.024484+00:00
-- url     : https://prove2.me/submissions/3e34c812-bfe0-442f-a160-5e591291984e

import Mathlib
import Definitions.hex_4a.hex_6f.Def_ExplainInfoDesign_Pooling
import Definitions.hex_62.hex_88.Def_ExplainInfoDesign_BiPooling
open MeasureTheory Set ExplainInfoDesign

theorem solution (F : Measure ℝ) (hF : IsContinuousPrior stateInterval F) {K : ℕ}
    (π : Scheme ℝ K) (hπ : IsPooling 2 stateInterval F π) :
    ∃ (n : ℕ) (b : ℕ → ℝ) (part : Fin K → Fin n), IsBiPoolingWith F π n b part := by
  classical
  obtain ⟨_hprior, hac, hfull⟩ := hF
  obtain ⟨N, P, part, hconv, hsub, _hcov, hover, hsupp, hcard, _hmean⟩ := hπ
  set l : Fin N → ℝ := fun i => sInf (P i) with hl
  set uu : Fin N → ℝ := fun i => sSup (P i) with huu
  -- properties of a cell of positive mass
  have cell : ∀ i, 0 < F (P i) → l i < uu i ∧ P i ⊆ Icc (l i) (uu i) ∧
      Ioo (l i) (uu i) ⊆ P i ∧ 0 ≤ l i ∧ uu i ≤ 1 := by
    intro i hi
    have hne : (P i).Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty] at h
      rw [h, measure_empty] at hi; exact lt_irrefl _ hi
    have hbb : BddBelow (P i) := ⟨0, fun x hx => (hsub i hx).1⟩
    have hba : BddAbove (P i) := ⟨1, fun x hx => (hsub i hx).2⟩
    have hsubI : P i ⊆ Icc (l i) (uu i) := fun x hx => ⟨csInf_le hbb hx, le_csSup hba hx⟩
    have h0 : 0 ≤ l i := le_csInf hne (fun x hx => (hsub i hx).1)
    have h1 : uu i ≤ 1 := csSup_le hne (fun x hx => (hsub i hx).2)
    have hIoo : Ioo (l i) (uu i) ⊆ P i := by
      intro x hx
      obtain ⟨a, ha, hax⟩ := exists_lt_of_csInf_lt hne hx.1
      obtain ⟨c, hc, hxc⟩ := exists_lt_of_lt_csSup hne hx.2
      have hoc : (P i).OrdConnected := (hconv i).ordConnected
      exact hoc.out ha hc ⟨hax.le, hxc.le⟩
    refine ⟨?_, hsubI, hIoo, h0, h1⟩
    by_contra hlt
    push Not at hlt
    have hv : volume (P i) = 0 := by
      apply measure_mono_null hsubI
      rw [Real.volume_Icc, ENNReal.ofReal_eq_zero]; linarith
    rw [hac hv] at hi; exact lt_irrefl _ hi
  -- separation of positive cells
  have sep : ∀ i j, i ≠ j → 0 < F (P i) → 0 < F (P j) → l i ≤ l j → uu i ≤ l j := by
    intro i j hij hi hj hle
    by_contra h
    push Not at h
    obtain ⟨hlu_i, -, hIi, -, -⟩ := cell i hi
    obtain ⟨hlu_j, -, hIj, -, -⟩ := cell j hj
    set c := min (uu i) (uu j)
    have hc : l j < c := lt_min h hlu_j
    have hsubIoo : Ioo (l j) c ⊆ P i ∩ P j := by
      intro x hx
      refine ⟨hIi ⟨lt_of_le_of_lt hle hx.1, lt_of_lt_of_le hx.2 (min_le_left _ _)⟩,
        hIj ⟨hx.1, lt_of_lt_of_le hx.2 (min_le_right _ _)⟩⟩
    have hmid : (l j + c) / 2 ∈ Ioo (l j) c := ⟨by linarith, by linarith⟩
    have hpos := hfull (Ioo (l j) c) isOpen_Ioo ⟨_, hmid, hsub j (hsubIoo hmid).2⟩
    have := measure_mono hsubIoo (μ := F)
    rw [hover i j hij] at this
    exact absurd (lt_of_lt_of_le hpos this) (lt_irrefl _)
  have linj : ∀ i j, 0 < F (P i) → 0 < F (P j) → l i = l j → i = j := by
    intro i j hi hj he
    by_contra hij
    have := sep i j hij hi hj he.le
    have := (cell i hi).1
    linarith
  -- null cells carry no signal
  have nullsig : ∀ s, ¬ 0 < F (P (part s)) → ∀ᵐ θ ∂F, π.sig s θ = 0 := by
    intro s hs
    have h0 : F (P (part s)) = 0 := by
      exact nonpos_iff_eq_zero.1 (not_lt.1 hs)
    have := (measure_eq_zero_iff_ae_notMem).1 h0
    filter_upwards [this, hsupp s] with θ h1 h2 using h2 h1
  have nullprob : ∀ s, ¬ 0 < F (P (part s)) → sigProb F π s = 0 := by
    intro s hs
    unfold sigProb
    exact integral_eq_zero_of_ae (nullsig s hs)
  -- sorting
  set S : Finset (Fin N) := Finset.univ.filter (fun i => 0 < F (P i)) with hS
  set L : Finset ℝ := S.image l with hL
  set r := L.card with hr
  set φ := L.orderIsoOfFin hr.symm
  have memL : ∀ i, 0 < F (P i) → l i ∈ L := fun i hi =>
    Finset.mem_image_of_mem l (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩)
  set e : Fin r → ℝ := fun k => (φ k : ℝ) with he
  have emem : ∀ k, ∃ j, 0 < F (P j) ∧ l j = e k := by
    intro k
    have := (φ k).2
    obtain ⟨j, hj, hje⟩ := Finset.mem_image.1 this
    exact ⟨j, (Finset.mem_filter.1 hj).2, hje⟩
  have e01 : ∀ k, 0 ≤ e k ∧ e k ≤ 1 := by
    intro k
    obtain ⟨j, hj, hje⟩ := emem k
    obtain ⟨hlu, -, -, h0, h1⟩ := cell j hj
    rw [← hje]; exact ⟨h0, by linarith⟩
  have emono : StrictMono e := fun a c h => by
    simp only [he]
    exact Subtype.coe_lt_coe.2 (φ.strictMono h)
  let rank : ∀ i, 0 < F (P i) → Fin r := fun i hi => φ.symm ⟨l i, memL i hi⟩
  have erank : ∀ i (hi : 0 < F (P i)), e (rank i hi) = l i := by
    intro i hi
    show ((φ (φ.symm ⟨l i, memL i hi⟩) : L) : ℝ) = l i
    rw [OrderIso.apply_symm_apply]
  let b : ℕ → ℝ := fun k => if k = 0 then 0 else if h : k - 1 < r then e ⟨k - 1, h⟩ else 1
  let part' : Fin K → Fin (r + 1) := fun s =>
    if h : 0 < F (P (part s)) then ⟨(rank (part s) h).val + 1, by omega⟩ else ⟨0, by omega⟩
  have bsucc : ∀ k : Fin r, b (k.val + 1) = e k := by
    intro k; simp [b]
  refine ⟨r + 1, b, part', ?_, ?_, ?_, ?_, ?_⟩
  · simp [b]
  · simp [b]
  · intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · simp only [b]
      by_cases h : 0 < r
      · simp [h, (e01 _).1]
      · simp [h]
    · have hi1 : i - 1 < r := by omega
      have hb : b i = e ⟨i - 1, hi1⟩ := by
        simp only [b]; rw [if_neg (by omega), dif_pos hi1]
      rw [hb]
      by_cases h : i < r
      · have hb' : b (i + 1) = e ⟨i, h⟩ := by
          simp only [b]; rw [if_neg (by omega), dif_pos (by omega)]
          exact congrArg e (Fin.ext (by simp))
        rw [hb']
        exact emono.monotone (Fin.mk_le_mk.2 (by omega))
      · have hb' : b (i + 1) = 1 := by
          simp only [b]; rw [if_neg (by omega), dif_neg (by omega)]
        rw [hb']; exact (e01 _).2
  · intro s
    by_cases hs : 0 < F (P (part s))
    · set i := part s
      have hp : part' s = ⟨(rank i hs).val + 1, by omega⟩ := by simp [part', hs, i]
      obtain ⟨hlu, hPI, -, -, h1⟩ := cell i hs
      have hlow : b (part' s) = l i := by
        rw [hp]; simp only
        rw [bsucc (rank i hs), erank i hs]
      have hup : uu i ≤ b ((part' s : ℕ) + 1) := by
        rw [hp]; simp only
        by_cases h : (rank i hs).val + 1 < r
        · have hb' : b ((rank i hs).val + 1 + 1) = e ⟨(rank i hs).val + 1, h⟩ := by
            simp only [b]; rw [if_neg (by omega), dif_pos (by omega)]
            exact congrArg e (Fin.ext (by simp))
          rw [hb']
          obtain ⟨j, hj, hje⟩ := emem ⟨(rank i hs).val + 1, h⟩
          have hlt : l i < l j := by
            rw [hje, ← erank i hs]; exact emono (Fin.lt_def.2 (Nat.lt_succ_self _))
          have hij : i ≠ j := fun h' => by rw [h'] at hlt; exact lt_irrefl _ hlt
          rw [← hje]; exact sep i j hij hs hj hlt.le
        · have hb' : b ((rank i hs).val + 1 + 1) = 1 := by
            simp only [b]; rw [if_neg (by omega), dif_neg (by omega)]
          rw [hb']; exact h1
      filter_upwards [hsupp s] with θ hθ hn
      apply hθ
      intro hmem
      apply hn
      have := hPI hmem
      rw [hlow]; exact ⟨this.1, this.2.trans hup⟩
    · filter_upwards [nullsig s hs] with θ hθ _ using hθ
  · intro i'
    by_cases hne : ∃ s0, part' s0 = i' ∧ 0 < sigProb F π s0
    · obtain ⟨s0, hs0, hp0⟩ := hne
      have hpos : ∀ s, 0 < sigProb F π s → 0 < F (P (part s)) := by
        intro s hs; by_contra h; rw [nullprob s h] at hs; exact lt_irrefl _ hs
      have key : ∀ s, part' s = i' ∧ 0 < sigProb F π s → part s = part s0 := by
        rintro s ⟨hs, hps⟩
        have h1 := hpos s hps
        have h2 := hpos s0 hp0
        have heq : part' s = part' s0 := hs.trans hs0.symm
        simp only [part', dif_pos h1, dif_pos h2, Fin.mk.injEq] at heq
        have heq' : rank (part s) h1 = rank (part s0) h2 := Fin.ext (by omega)
        have := congrArg e heq'
        rw [erank _ h1, erank _ h2] at this
        exact linj _ _ h1 h2 this
      calc (Finset.univ.filter fun s => part' s = i' ∧ 0 < sigProb F π s).card
          ≤ (Finset.univ.filter fun s => part s = part s0 ∧ 0 < sigProb F π s).card := by
            apply Finset.card_le_card
            intro s hs
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
            exact ⟨key s hs, hs.2⟩
        _ ≤ 2 := hcard _
    · push Not at hne
      have : (Finset.univ.filter fun s => part' s = i' ∧ 0 < sigProb F π s) = ∅ := by
        ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_and]
        intro h; exact not_lt.2 (hne s h)
      rw [this]; simp
