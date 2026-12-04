-- Prove2me | solution 1 for MultiphaseDisj.claim_4_3
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T10:58:15.710767+00:00
-- url     : https://prove2.me/submissions/4fe35f98-5687-4dde-b417-066a9153537b

import Mathlib
import Definitions.hex_2e.hex_bf.Def_MultiphaseDisj_Rectangle


open MultiphaseDisj

lemma mpd43_pr_unif {β : Type*} [Fintype β] [DecidableEq β] (S : Finset β) (E : β → Prop)
    [DecidablePred E] :
    pr (unif S) E = (((S.filter E).card : ℕ) : ℝ) / S.card := by
  unfold pr unif
  rw [Finset.sum_congr rfl (g := fun ω => if ω ∈ S.filter E then 1 / (S.card : ℝ) else 0)
    (fun ω _ => by simp only [Finset.mem_filter]; split_ifs <;> tauto), Finset.sum_ite_mem, Finset.univ_inter,
    Finset.sum_const, nsmul_eq_mul]
  ring

lemma mpd43_desc (M N : ℕ) (h : M ≤ N) :
    ∀ k : ℕ, M.descFactorial k * N ^ k ≤ N.descFactorial k * M ^ k
  | 0 => by simp
  | k + 1 => by
    have ih := mpd43_desc M N h k
    have h2 : (M - k) * N ≤ (N - k) * M := by
      rw [tsub_mul, tsub_mul, mul_comm M N]
      exact Nat.sub_le_sub_left (Nat.mul_le_mul_left k h) _
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ, pow_succ]
    calc (M - k) * M.descFactorial k * (N ^ k * N)
        = (M.descFactorial k * N ^ k) * ((M - k) * N) := by ring
      _ ≤ (N.descFactorial k * M ^ k) * ((N - k) * M) := Nat.mul_le_mul ih h2
      _ = (N - k) * N.descFactorial k * (M ^ k * M) := by ring

lemma mpd43_choose (M N k : ℕ) (h : M ≤ N) :
    M.choose k * N ^ k ≤ N.choose k * M ^ k := by
  have := mpd43_desc M N h k
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose,
    mul_assoc, mul_assoc] at this
  exact Nat.le_of_mul_le_mul_left this (Nat.factorial_pos k)

lemma mpd43_disj_card (N s : ℕ) (V : Finset (Fin N)) :
    ((Finset.powersetCard s (Finset.univ : Finset (Fin N))).filter (fun a => Disjoint a V)) =
      Finset.powersetCard s Vᶜ := by
  ext a
  simp [Finset.mem_powersetCard, Finset.subset_compl_iff_disjoint_right, and_comm]

lemma mpd43_super_card (N s : ℕ) (T : Finset (Fin N)) (hT : T.card ≤ s) (hs : s ≤ N) :
    ((Finset.powersetCard s (Finset.univ : Finset (Fin N))).filter (fun a => T ⊆ a)).card =
      (N - T.card).choose (s - T.card) := by
  have : ((Finset.powersetCard s (Finset.univ : Finset (Fin N))).filter (fun a => T ⊆ a)).card =
      (Finset.powersetCard (N - s) Tᶜ).card := by
    apply Finset.card_nbij' (fun a => aᶜ) (fun a => aᶜ)
    · intro a ha
      simp only [Finset.coe_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        Set.mem_ofPred_eq] at ha
      simp [Finset.mem_powersetCard, Finset.card_compl, ha.1, ha.2]
    · intro a ha
      simp only [Finset.mem_coe, Finset.mem_powersetCard] at ha
      simp [Finset.mem_powersetCard, Finset.card_compl, ha.2]
      exact ⟨by omega, Finset.subset_compl_comm.mp ha.1⟩
    · intro a _; simp
    · intro a _; simp
  rw [this, Finset.card_powersetCard, Finset.card_compl, Fintype.card_fin]
  rw [show s - T.card = (N - T.card) - (N - s) by omega]
  rw [Nat.choose_symm (by omega)]

theorem solution (N s : ℕ) (hs : 1 ≤ s) (hsN : s ≤ N) :
    (∀ (P : Finset (Fin N)) (k : ℕ), 1 ≤ k →
      pr (unif (Finset.powersetCard s (Finset.univ : Finset (Fin N))))
          (fun a => k ≤ (a ∩ P).card) ≤
        (P.card.choose k : ℝ) * ((s : ℝ) / N) ^ k ∧
      (P.card.choose k : ℝ) * ((s : ℝ) / N) ^ k ≤
        (Real.exp 1 * P.card * s / (k * N)) ^ k) ∧
    (∀ V : Finset (Fin N),
      pr (unif (Finset.powersetCard s (Finset.univ : Finset (Fin N))))
          (fun a => Disjoint a V) ≤ (1 - (V.card : ℝ) / N) ^ s ∧
      (1 - (V.card : ℝ) / N) ^ s ≤ Real.exp (-((s : ℝ) * V.card / N))) := by
  have hN : 0 < N := by omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hS : (Finset.powersetCard s (Finset.univ : Finset (Fin N))).card = N.choose s := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hC : (0 : ℝ) < (N.choose s : ℕ) := by exact_mod_cast Nat.choose_pos hsN
  refine ⟨fun P k hk => ⟨?_, ?_⟩, fun V => ⟨?_, ?_⟩⟩
  · rw [mpd43_pr_unif, hS]
    by_cases hks : k ≤ s
    · set F := (Finset.powersetCard s (Finset.univ : Finset (Fin N))).filter
        (fun a => k ≤ (a ∩ P).card) with hF
      have hsub : F ⊆ (P.powersetCard k).biUnion (fun T =>
          (Finset.powersetCard s (Finset.univ : Finset (Fin N))).filter (fun a => T ⊆ a)) := by
        intro a ha
        rw [hF, Finset.mem_filter] at ha
        obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq ha.2
        rw [Finset.mem_biUnion]
        refine ⟨T, Finset.mem_powersetCard.mpr ⟨hT.trans Finset.inter_subset_right, hTc⟩, ?_⟩
        exact Finset.mem_filter.mpr ⟨ha.1, hT.trans Finset.inter_subset_left⟩
      have hcard : F.card ≤ P.card.choose k * (N - k).choose (s - k) := by
        refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
        rw [Finset.sum_congr rfl (g := fun _ => (N - k).choose (s - k)), Finset.sum_const,
          Finset.card_powersetCard, smul_eq_mul]
        intro T hT
        have hTk := (Finset.mem_powersetCard.mp hT).2
        rw [mpd43_super_card N s T (by omega) hsN, hTk]
      have hkey : (N - k).choose (s - k) * N ^ k ≤ N.choose s * s ^ k := by
        have h1 := Nat.choose_mul (n := N) (k := s) (s := k) hks
        have h2 := mpd43_choose s N k hsN
        have hpos := Nat.choose_pos (hks.trans hsN)
        refine Nat.le_of_mul_le_mul_left ?_ hpos
        calc N.choose k * ((N - k).choose (s - k) * N ^ k)
            = N.choose s * (s.choose k * N ^ k) := by rw [← mul_assoc, ← h1]; ring
          _ ≤ N.choose s * (N.choose k * s ^ k) := Nat.mul_le_mul_left _ h2
          _ = N.choose k * (N.choose s * s ^ k) := by ring
      have hnat : F.card * N ^ k ≤ P.card.choose k * s ^ k * N.choose s := by
        calc F.card * N ^ k ≤ P.card.choose k * (N - k).choose (s - k) * N ^ k :=
              Nat.mul_le_mul_right _ hcard
          _ = P.card.choose k * ((N - k).choose (s - k) * N ^ k) := by ring
          _ ≤ P.card.choose k * (N.choose s * s ^ k) := Nat.mul_le_mul_left _ hkey
          _ = P.card.choose k * s ^ k * N.choose s := by ring
      rw [div_pow, ← mul_div_assoc, div_le_div_iff₀ hC (by positivity)]
      exact_mod_cast hnat
    · have hE : (Finset.powersetCard s (Finset.univ : Finset (Fin N))).filter
          (fun a => k ≤ (a ∩ P).card) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro a ha
        have := Finset.card_le_card (Finset.inter_subset_left (s₁ := a) (s₂ := P))
        rw [(Finset.mem_powersetCard.mp ha).2] at this
        omega
      rw [hE, Finset.card_empty, Nat.cast_zero, zero_div]
      positivity
  · have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    have h1 := Real.pow_div_factorial_le_exp (k : ℝ) hk0.le k
    have hf : (0 : ℝ) < (k.factorial : ℕ) := by exact_mod_cast Nat.factorial_pos k
    have h2 : 1 / ((k.factorial : ℕ) : ℝ) ≤ (Real.exp 1 / k) ^ k := by
      rw [div_pow, Real.exp_one_pow, le_div_iff₀ (by positivity)]
      rw [div_le_iff₀ hf] at h1
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hf]
      exact h1
    have h3 : (P.card.choose k : ℝ) ≤ (P.card : ℝ) ^ k / (k.factorial : ℕ) :=
      Nat.choose_le_pow_div k P.card
    have h4 : (Real.exp 1 * P.card * s / (k * N)) ^ k =
        (P.card : ℝ) ^ k * (Real.exp 1 / k) ^ k * ((s : ℝ) / N) ^ k := by
      rw [← mul_pow, ← mul_pow]
      congr 1
      field_simp
    rw [h4]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    refine h3.trans ?_
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  · have hv : V.card ≤ N := by
      simpa using Finset.card_le_univ V
    rw [mpd43_pr_unif, mpd43_disj_card, Finset.card_powersetCard, Finset.card_compl,
      Fintype.card_fin, hS]
    have hsub : (1 - (V.card : ℝ) / N) = ((N - V.card : ℕ) : ℝ) / N := by
      rw [Nat.cast_sub hv]; field_simp
    rw [hsub, div_pow, div_le_div_iff₀ hC (by positivity)]
    rw [mul_comm ((N - V.card : ℕ) ^ s : ℝ)]
    exact_mod_cast mpd43_choose (N - V.card) N s (Nat.sub_le _ _)
  · have hv : (V.card : ℝ) ≤ N := by
      exact_mod_cast (by simpa using Finset.card_le_univ V)
    have h0 : 0 ≤ 1 - (V.card : ℝ) / N := by
      rw [sub_nonneg, div_le_one hNr]; exact hv
    have h1 : 1 - (V.card : ℝ) / N ≤ Real.exp (-((V.card : ℝ) / N)) := by
      have := Real.add_one_le_exp (-((V.card : ℝ) / N)); linarith
    calc (1 - (V.card : ℝ) / N) ^ s ≤ Real.exp (-((V.card : ℝ) / N)) ^ s :=
          pow_le_pow_left₀ h0 h1 s
      _ = Real.exp (-((s : ℝ) * V.card / N)) := by
          rw [← Real.exp_nat_mul]; congr 1; ring

