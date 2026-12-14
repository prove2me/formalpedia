-- Prove2me | solution 1 for LogBarrierIPM.Iterations.lemma_11
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T12:43:45.989333+00:00
-- url     : https://prove2.me/submissions/d1d1123c-0184-4f73-99e2-b7e744b57ad5

import Mathlib
import Definitions.hex_fd.hex_58.Def_LogBarrierIPM_Iterations_LogMetrics
import Definitions.hex_6a.hex_aa.Def_LogBarrierIPM_Iterations_MonomialMatrix

open LogBarrierIPM.Iterations

namespace P2M_64bef6fd

lemma tpow_bot (t : ℝ) : tpow t ⊥ = 0 := rfl

lemma tpow_coe (t a : ℝ) : tpow t (a : WithBot ℝ) = t ^ a := rfl

lemma tpow_add (t : ℝ) (ht : 0 < t) (x y : WithBot ℝ) :
    tpow t (x + y) = tpow t x * tpow t y := by
  induction x using WithBot.recBotCoe with
  | bot => simp [tpow_bot]
  | coe a =>
    induction y using WithBot.recBotCoe with
    | bot => simp [tpow_bot]
    | coe b => rw [← WithBot.coe_add, tpow_coe, tpow_coe, tpow_coe, Real.rpow_add ht]

lemma tpow_sum {ι : Type*} (t : ℝ) (ht : 0 < t) (s : Finset ι) (f : ι → WithBot ℝ) :
    ∏ i ∈ s, tpow t (f i) = tpow t (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty, ← WithBot.coe_zero, tpow_coe, Real.rpow_zero]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, tpow_add t ht]

/-- the sign-and-`ε` factor of the term of `σ` in the Leibniz expansion -/
noncomputable def gsign {d : ℕ} (ε : Matrix (Fin d) (Fin d) ℝ) (σ : Equiv.Perm (Fin d)) : ℝ :=
  ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, ε i (σ i)

lemma det_expand {d : ℕ} (α : Matrix (Fin d) (Fin d) (WithBot ℝ))
    (ε : Matrix (Fin d) (Fin d) ℝ) (t : ℝ) (ht : 0 < t) :
    (monoEval α ε t).det = ∑ σ : Equiv.Perm (Fin d), gsign ε σ * tpow t (permExp α σ) := by
  rw [← Matrix.det_transpose, Matrix.det_apply]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Units.smul_def, zsmul_eq_mul]
  simp only [Matrix.transpose_apply, monoEval, permExp, gsign]
  rw [Finset.prod_mul_distrib, tpow_sum t ht, mul_assoc]

lemma fiber_sum {d : ℕ} (α : Matrix (Fin d) (Fin d) (WithBot ℝ))
    (ε : Matrix (Fin d) (Fin d) ℝ) (t : ℝ) (β : ℝ)
    [DecidablePred (fun σ : Equiv.Perm (Fin d) => permExp α σ = (β : WithBot ℝ))] :
    ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin d) => permExp α σ = (β : WithBot ℝ)),
      gsign ε σ * tpow t (permExp α σ)
    = detCoeff α ε β * t ^ β := by
  rw [Finset.sum_filter, detCoeff, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro σ _
  by_cases h : permExp α σ = (β : WithBot ℝ)
  · simp only [if_pos h]; rw [h, tpow_coe, gsign]
  · simp only [if_neg h, zero_mul]

lemma expGap_pos {d : ℕ} (α : Matrix (Fin d) (Fin d) (WithBot ℝ))
    (p : Equiv.Perm (Fin d) × Equiv.Perm (Fin d)) (η : ℝ)
    (h : expGap α p = (η : WithTop ℝ)) : 0 < η := by
  unfold expGap at h
  induction h1 : permExp α p.1 using WithBot.recBotCoe with
  | bot => rw [h1] at h; simp at h
  | coe a =>
    induction h2 : permExp α p.2 using WithBot.recBotCoe with
    | bot => rw [h1, h2] at h; simp at h
    | coe b =>
      rw [h1, h2] at h
      simp only at h
      split_ifs at h with hab
      · have := WithTop.coe_injective h
        linarith
      · simp at h

lemma expGap_coe {d : ℕ} (α : Matrix (Fin d) (Fin d) (WithBot ℝ))
    (σ τ : Equiv.Perm (Fin d)) (a b : ℝ) (ha : permExp α σ = (a : WithBot ℝ))
    (hb : permExp α τ = (b : WithBot ℝ)) (hab : 0 < a - b) :
    expGap α (σ, τ) = ((a - b : ℝ) : WithTop ℝ) := by
  unfold expGap
  rw [ha, hb]
  simp only
  rw [if_pos hab]

lemma detCoeff_int {d : ℕ} (α : Matrix (Fin d) (Fin d) (WithBot ℝ))
    (ε : Matrix (Fin d) (Fin d) ℝ) (hε : ∀ i j, ε i j = 1 ∨ ε i j = -1) (β : ℝ) :
    ∃ n : ℤ, detCoeff α ε β = n := by
  classical
  set e : Fin d → Fin d → ℤ := fun i j => if ε i j = 1 then 1 else -1 with he
  have hee : ∀ i j, ((e i j : ℤ) : ℝ) = ε i j := by
    intro i j
    rcases hε i j with h | h
    · simp [he, h]
    · have : ε i j ≠ 1 := by rw [h]; norm_num
      simp only [he, if_neg this]; push_cast; exact h.symm
  refine ⟨∑ σ : Equiv.Perm (Fin d), if permExp α σ = (β : WithBot ℝ) then
      (Equiv.Perm.sign σ : ℤ) * ∏ i, e i (σ i) else 0, ?_⟩
  unfold detCoeff
  push_cast
  apply Finset.sum_congr rfl
  intro σ _
  split_ifs
  · simp [hee]
  · rfl

lemma gsign_abs {d : ℕ} (ε : Matrix (Fin d) (Fin d) ℝ) (hε : ∀ i j, ε i j = 1 ∨ ε i j = -1)
    (σ : Equiv.Perm (Fin d)) : |gsign ε σ| = 1 := by
  unfold gsign
  rw [abs_mul, Finset.abs_prod]
  have h1 : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  have h2 : ∀ i, |ε i (σ i)| = 1 := fun i => by rcases hε i (σ i) with h | h <;> simp [h]
  rw [h1, Finset.prod_congr rfl (fun i _ => h2 i)]
  simp

end P2M_64bef6fd

theorem solution {d : ℕ} (α : Matrix (Fin d) (Fin d) (WithBot ℝ))
    (ε : Matrix (Fin d) (Fin d) ℝ) (hε : ∀ i j, ε i j = 1 ∨ ε i j = -1) (t : ℝ) (ht : 1 < t) :
    logt t |(monoEval α ε t).det| ≤
        valDet α ε + ((Real.logb t (Nat.factorial d) : ℝ) : WithBot ℝ) ∧
      ((∀ η : ℝ, etaM α = (η : WithTop ℝ) → (Nat.factorial d : ℝ) ^ (1 / η) ≤ t) →
        valDet α ε ≤
          logt t |(monoEval α ε t).det| + ((Real.logb t (Nat.factorial d) : ℝ) : WithBot ℝ)) := by
  classical
  have ht0 : 0 < t := by linarith
  obtain ⟨G, hG⟩ : ∃ G : Finset (Equiv.Perm (Fin d)), G = Finset.univ.filter
      (fun σ => ∃ β : ℝ, permExp α σ = (β : WithBot ℝ) ∧ detCoeff α ε β ≠ 0) := ⟨_, rfl⟩
  have hmemG : ∀ σ, σ ∈ G ↔ ∃ β : ℝ, permExp α σ = (β : WithBot ℝ) ∧ detCoeff α ε β ≠ 0 := by
    intro σ; rw [hG]; simp
  have hval : valDet α ε = G.sup (permExp α) := by
    rw [hG]; unfold valDet; rfl
  have hdet := P2M_64bef6fd.det_expand α ε t ht0
  -- the terms outside `G` cancel fibrewise
  have hdetG : (monoEval α ε t).det = ∑ σ ∈ G, P2M_64bef6fd.gsign ε σ * tpow t (permExp α σ) := by
    rw [hdet, ← Finset.sum_sdiff (Finset.subset_univ G)]
    rw [add_eq_right]
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ \ G)
        (t := (Finset.univ \ G).image (permExp α)) (g := permExp α)
        (fun σ hσ => Finset.mem_image_of_mem _ hσ)]
    apply Finset.sum_eq_zero
    intro b hb
    obtain ⟨σ0, hσ0, hσ0b⟩ := Finset.mem_image.mp hb
    induction b using WithBot.recBotCoe with
    | bot =>
      apply Finset.sum_eq_zero
      intro σ hσ
      rw [(Finset.mem_filter.mp hσ).2, P2M_64bef6fd.tpow_bot, mul_zero]
    | coe β =>
      have hβ : detCoeff α ε β = 0 := by
        by_contra hne
        exact (Finset.mem_sdiff.mp hσ0).2 ((hmemG σ0).mpr ⟨β, hσ0b, hne⟩)
      have hfib : (Finset.univ \ G).filter (fun σ => permExp α σ = (β : WithBot ℝ))
          = Finset.univ.filter (fun σ => permExp α σ = (β : WithBot ℝ)) := by
        ext σ
        simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
        constructor
        · exact fun h => h.2
        · intro h
          refine ⟨?_, h⟩
          rw [hmemG]
          rintro ⟨β', hβ', hne⟩
          rw [h] at hβ'
          have := WithBot.coe_injective hβ'
          rw [← this] at hne
          exact hne hβ
      rw [hfib, P2M_64bef6fd.fiber_sum, hβ, zero_mul]
  have hg1 : ∀ σ, |P2M_64bef6fd.gsign ε σ| = 1 := P2M_64bef6fd.gsign_abs ε hε
  have hcard : (Finset.univ : Finset (Equiv.Perm (Fin d))).card = d.factorial := by
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  have hFpos : (0 : ℝ) < d.factorial := by exact_mod_cast Nat.factorial_pos d
  rcases G.eq_empty_or_nonempty with hGe | hGne
  · -- `G` empty: the determinant vanishes and `val = ⊥`
    have hd0 : (monoEval α ε t).det = 0 := by rw [hdetG, hGe, Finset.sum_empty]
    have hv : valDet α ε = ⊥ := by rw [hval, hGe, Finset.sup_empty]
    have hl : logt t |(monoEval α ε t).det| = ⊥ := by
      unfold logt; rw [hd0, abs_zero, if_neg (lt_irrefl 0)]
    rw [hv, hl]
    exact ⟨by simp, fun _ => bot_le⟩
  · obtain ⟨σs, hσsG, hsup⟩ := Finset.exists_mem_eq_sup G hGne (permExp α)
    obtain ⟨V, hσsV, hcV⟩ := (hmemG σs).mp hσsG
    have hvalV : valDet α ε = (V : WithBot ℝ) := by rw [hval, hsup, hσsV]
    have hle : ∀ σ ∈ G, ∃ β : ℝ, permExp α σ = (β : WithBot ℝ) ∧ β ≤ V := by
      intro σ hσ
      obtain ⟨β, hβ, -⟩ := (hmemG σ).mp hσ
      refine ⟨β, hβ, ?_⟩
      have := Finset.le_sup (f := permExp α) hσ
      rw [hsup, hσsV, hβ] at this
      exact WithBot.coe_le_coe.mp this
    have htV : 0 < t ^ V := Real.rpow_pos_of_pos ht0 _
    have hterm : ∀ σ ∈ G, |P2M_64bef6fd.gsign ε σ * tpow t (permExp α σ)| ≤ t ^ V := by
      intro σ hσ
      obtain ⟨β, hβ, hβV⟩ := hle σ hσ
      rw [abs_mul, hg1, one_mul, hβ, P2M_64bef6fd.tpow_coe,
        abs_of_pos (Real.rpow_pos_of_pos ht0 _)]
      exact Real.rpow_le_rpow_of_exponent_le ht.le hβV
    constructor
    · -- Part 1: `log_t |det| ≤ val + log_t d!`
      rw [hvalV]
      by_cases hd0 : (monoEval α ε t).det = 0
      · have hl : logt t |(monoEval α ε t).det| = ⊥ := by
          unfold logt; rw [hd0, abs_zero, if_neg (lt_irrefl 0)]
        rw [hl]; exact bot_le
      · have hpos : 0 < |(monoEval α ε t).det| := abs_pos.mpr hd0
        have hl : logt t |(monoEval α ε t).det|
            = ((Real.logb t |(monoEval α ε t).det| : ℝ) : WithBot ℝ) := by
          unfold logt; rw [if_pos hpos]
        rw [hl, ← WithBot.coe_add, WithBot.coe_le_coe]
        have hGcard : (G.card : ℝ) ≤ d.factorial := by
          rw [← hcard]; exact_mod_cast Finset.card_le_card (Finset.subset_univ G)
        have hbound : |(monoEval α ε t).det| ≤ (d.factorial : ℝ) * t ^ V := by
          rw [hdetG]
          calc |∑ σ ∈ G, P2M_64bef6fd.gsign ε σ * tpow t (permExp α σ)|
              ≤ ∑ σ ∈ G, |P2M_64bef6fd.gsign ε σ * tpow t (permExp α σ)| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ σ ∈ G, t ^ V := Finset.sum_le_sum hterm
            _ = G.card * t ^ V := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ d.factorial * t ^ V := mul_le_mul_of_nonneg_right hGcard htV.le
        calc Real.logb t |(monoEval α ε t).det|
            ≤ Real.logb t ((d.factorial : ℝ) * t ^ V) := Real.logb_le_logb_of_le ht hpos hbound
          _ = V + Real.logb t (d.factorial) := by
              rw [Real.logb_mul hFpos.ne' htV.ne', Real.logb_rpow ht0 ht.ne']
              ring
    · -- Part 2: `val ≤ log_t |det| + log_t d!` under the threshold condition
      intro hthr
      rw [hvalV]
      have hsplit : ∑ σ ∈ G, P2M_64bef6fd.gsign ε σ * tpow t (permExp α σ)
          = ∑ σ ∈ G.filter (fun σ => permExp α σ = (V : WithBot ℝ)),
              P2M_64bef6fd.gsign ε σ * tpow t (permExp α σ)
            + ∑ σ ∈ G.filter (fun σ => ¬ permExp α σ = (V : WithBot ℝ)),
              P2M_64bef6fd.gsign ε σ * tpow t (permExp α σ) :=
        (Finset.sum_filter_add_sum_filter_not G _ _).symm
      have hfibV : G.filter (fun σ => permExp α σ = (V : WithBot ℝ))
          = Finset.univ.filter (fun σ => permExp α σ = (V : WithBot ℝ)) := by
        ext σ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · exact fun h => h.2
        · intro h
          exact ⟨(hmemG σ).mpr ⟨V, h, hcV⟩, h⟩
      have hfirst : ∑ σ ∈ G.filter (fun σ => permExp α σ = (V : WithBot ℝ)),
          P2M_64bef6fd.gsign ε σ * tpow t (permExp α σ) = detCoeff α ε V * t ^ V := by
        rw [hfibV]; exact P2M_64bef6fd.fiber_sum α ε t V
      have hgap : ∀ σ ∈ G.filter (fun σ => ¬ permExp α σ = (V : WithBot ℝ)),
          |P2M_64bef6fd.gsign ε σ * tpow t (permExp α σ)| ≤ t ^ V / d.factorial := by
        intro σ hσ
        obtain ⟨hσG, hσV⟩ := Finset.mem_filter.mp hσ
        obtain ⟨β, hβ, hβV⟩ := hle σ hσG
        have hβlt : β < V := lt_of_le_of_ne hβV (fun h => hσV (by rw [hβ, h]))
        have hgap_le : etaM α ≤ ((V - β : ℝ) : WithTop ℝ) := by
          rw [← P2M_64bef6fd.expGap_coe α σs σ V β hσsV hβ (by linarith)]
          exact Finset.inf_le (Finset.mem_univ _)
        obtain ⟨η, hη⟩ : ∃ η : ℝ, etaM α = (η : WithTop ℝ) := by
          have hne : etaM α ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hgap_le
          obtain ⟨x, hx⟩ := WithTop.ne_top_iff_exists.mp hne
          exact ⟨x, hx.symm⟩
        have hηpos : 0 < η := by
          obtain ⟨p, -, hp⟩ := Finset.exists_mem_eq_inf
            (Finset.univ : Finset (Equiv.Perm (Fin d) × Equiv.Perm (Fin d)))
            Finset.univ_nonempty (expGap α)
          apply P2M_64bef6fd.expGap_pos α p η
          rw [← hp]; exact hη
        have hηle : η ≤ V - β := by rw [hη] at hgap_le; exact WithTop.coe_le_coe.mp hgap_le
        have hthrη := hthr η hη
        have hFt : (d.factorial : ℝ) ≤ t ^ η := by
          calc (d.factorial : ℝ) = ((d.factorial : ℝ) ^ (1 / η)) ^ η := by
                rw [← Real.rpow_mul hFpos.le, one_div, inv_mul_cancel₀ hηpos.ne', Real.rpow_one]
            _ ≤ t ^ η := Real.rpow_le_rpow (Real.rpow_nonneg hFpos.le _) hthrη hηpos.le
        rw [abs_mul, hg1, one_mul, hβ, P2M_64bef6fd.tpow_coe,
          abs_of_pos (Real.rpow_pos_of_pos ht0 _)]
        calc t ^ β ≤ t ^ (V - η) := Real.rpow_le_rpow_of_exponent_le ht.le (by linarith)
          _ = t ^ V / t ^ η := Real.rpow_sub ht0 V η
          _ ≤ t ^ V / d.factorial := div_le_div_of_nonneg_left htV.le hFpos hFt
      have hcount : ((G.filter (fun σ => ¬ permExp α σ = (V : WithBot ℝ))).card : ℝ) + 1
          ≤ d.factorial := by
        have hsub : G.filter (fun σ => ¬ permExp α σ = (V : WithBot ℝ))
            ⊆ Finset.univ.erase σs := by
          intro σ hσ
          rw [Finset.mem_erase]
          refine ⟨?_, Finset.mem_univ _⟩
          rintro rfl
          exact (Finset.mem_filter.mp hσ).2 hσsV
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), hcard] at h1
        have h2 : 1 ≤ d.factorial := Nat.factorial_pos d
        have h3 : (G.filter (fun σ => ¬ permExp α σ = (V : WithBot ℝ))).card + 1
            ≤ d.factorial := by omega
        exact_mod_cast h3
      have hcV1 : 1 ≤ |detCoeff α ε V| := by
        obtain ⟨n, hn⟩ := P2M_64bef6fd.detCoeff_int α ε hε V
        rw [hn] at hcV ⊢
        have hn0 : n ≠ 0 := by intro h; apply hcV; rw [h]; simp
        have : (1 : ℤ) ≤ |n| := Int.one_le_abs hn0
        rw [← Int.cast_abs]; exact_mod_cast this
      set N := (G.filter (fun σ => ¬ permExp α σ = (V : WithBot ℝ))).card with hN
      have hsecond : |∑ σ ∈ G.filter (fun σ => ¬ permExp α σ = (V : WithBot ℝ)),
          P2M_64bef6fd.gsign ε σ * tpow t (permExp α σ)| ≤ N * (t ^ V / d.factorial) := by
        calc _ ≤ ∑ σ ∈ G.filter (fun σ => ¬ permExp α σ = (V : WithBot ℝ)),
              |P2M_64bef6fd.gsign ε σ * tpow t (permExp α σ)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ σ ∈ G.filter (fun σ => ¬ permExp α σ = (V : WithBot ℝ)),
              t ^ V / d.factorial := Finset.sum_le_sum hgap
          _ = N * (t ^ V / d.factorial) := by rw [Finset.sum_const, nsmul_eq_mul]
      have hlower : t ^ V / d.factorial ≤ |(monoEval α ε t).det| := by
        rw [hdetG, hsplit, hfirst]
        set B := ∑ σ ∈ G.filter (fun σ => ¬ permExp α σ = (V : WithBot ℝ)),
          P2M_64bef6fd.gsign ε σ * tpow t (permExp α σ) with hB
        have h1 : t ^ V ≤ |detCoeff α ε V * t ^ V| := by
          rw [abs_mul, abs_of_pos htV]; nlinarith
        have h2 : |detCoeff α ε V * t ^ V| - |B| ≤ |detCoeff α ε V * t ^ V + B| := by
          have := abs_sub_abs_le_abs_sub (detCoeff α ε V * t ^ V) (-B)
          rwa [abs_neg, sub_neg_eq_add] at this
        have h3 : t ^ V / d.factorial + N * (t ^ V / d.factorial) ≤ t ^ V := by
          calc t ^ V / d.factorial + N * (t ^ V / d.factorial)
              = ((N : ℝ) + 1) * (t ^ V / d.factorial) := by ring
            _ ≤ (d.factorial : ℝ) * (t ^ V / d.factorial) :=
                mul_le_mul_of_nonneg_right hcount (div_pos htV hFpos).le
            _ = t ^ V := by field_simp
        linarith
      have hdpos : 0 < |(monoEval α ε t).det| := lt_of_lt_of_le (div_pos htV hFpos) hlower
      have hl : logt t |(monoEval α ε t).det|
          = ((Real.logb t |(monoEval α ε t).det| : ℝ) : WithBot ℝ) := by
        unfold logt; rw [if_pos hdpos]
      rw [hl, ← WithBot.coe_add, WithBot.coe_le_coe]
      have := Real.logb_le_logb_of_le ht (div_pos htV hFpos) hlower
      rw [Real.logb_div htV.ne' hFpos.ne', Real.logb_rpow ht0 ht.ne'] at this
      linarith
