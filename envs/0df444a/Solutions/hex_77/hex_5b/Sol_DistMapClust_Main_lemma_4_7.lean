-- Prove2me | solution 1 for DistMapClust.Main.lemma_4_7
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T00:26:50.370985+00:00
-- url     : https://prove2.me/submissions/96a1fcaf-3654-45ee-9e88-775acacc411d

import Mathlib
import Definitions.hex_1d.hex_37.Def_DistMapClust_Main_Selection

open DistMapClust.Main

lemma bb_ge_two (I : SelInstance) (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) : 2 ≤ I.bb ε := by
  unfold SelInstance.bb
  have hn : (1:ℝ) ≤ I.n := by exact_mod_cast I.n_pos
  have hd : (1:ℝ) ≤ I.d := by exact_mod_cast I.d_pos
  have h1 : 1 < (I.n : ℝ) * I.d / ε := by
    rw [lt_div_iff₀ hε]; nlinarith
  have hpos : 0 < Real.logb (1 + ε) ((I.n : ℝ) * I.d / ε) :=
    Real.logb_pos (by linarith) h1
  have : 1 ≤ ⌈Real.logb (1 + ε) ((I.n : ℝ) * I.d / ε)⌉₊ := Nat.one_le_iff_ne_zero.mpr
    (by rw [Ne, Nat.ceil_eq_zero, not_le]; exact hpos)
  omega

lemma cast_inf'_real {ι : Type} (s : Finset ι) (H : s.Nonempty) (f : ι → ℕ) :
    ((s.inf' H f : ℕ) : ℝ) = s.inf' H (fun i => (f i : ℝ)) := by
  obtain ⟨i, hi, he⟩ := s.exists_mem_eq_inf' H f
  apply le_antisymm
  · rw [Finset.le_inf'_iff]
    intro j hj
    have := Finset.inf'_le f hj
    exact_mod_cast this
  · rw [he]; exact Finset.inf'_le (fun i => (f i : ℝ)) hi

theorem solution :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∀ I : SelInstance, I.Valid → I.IsNice ε →
      ∀ (a : Fin I.d → ℝ) (v : Fin I.n → Fin I.ψ → Fin I.d → ℕ), I.NiceRep ε a v →
      ∀ (σ : Fin I.n → Fin I.ψ) (c : Fin I.d → ℕ → ℕ), I.IsNiceCount ε c →
        (∀ i j, j ≤ I.bb ε → I.selCount v σ i j ≤ c i j) →
        ∃ σ' : Fin I.n → Fin I.ψ, I.IsNiceSelection ε v c σ' := by
  classical
  refine ⟨1, one_pos, ?_⟩
  intro ε hε hε1 I _ _ a v hrep σ c _ hcσ
  haveI : Nonempty (Fin I.d) := ⟨⟨0, I.d_pos⟩⟩
  haveI : Nonempty (Fin I.ψ) := ⟨⟨0, I.ψ_pos⟩⟩
  set b := I.bb ε with hb
  have hb2 : 2 ≤ b := bb_ge_two I ε hε hε1
  set K : ℝ := (I.d : ℝ) * b / ε with hK
  have hd1 : (1:ℝ) ≤ I.d := by exact_mod_cast I.d_pos
  have hb2r : (2:ℝ) ≤ b := by exact_mod_cast hb2
  have hKpos : 0 < K := by positivity
  have hK1 : 1 < K := by
    rw [hK, lt_div_iff₀ hε]; nlinarith
  let mn : Fin I.n → Fin I.ψ → ℕ := fun p ℓ => Finset.univ.inf' Finset.univ_nonempty
    (fun i => c i (v p ℓ i))
  have hv : ∀ p ℓ i, b / 2 ≤ v p ℓ i ∧ v p ℓ i ≤ b := fun p ℓ i =>
    ⟨(hrep.2 p ℓ i).1, (hrep.2 p ℓ i).2.1⟩
  -- the own values have positive count
  have hmn1 : ∀ p, 1 ≤ mn p (σ p) := by
    intro p
    simp only [mn, Finset.le_inf'_iff, Finset.mem_univ, forall_true_left]
    intro i
    have h := hcσ i (v p (σ p) i) (hv p (σ p) i).2
    have : 1 ≤ I.selCount v σ i (v p (σ p) i) := by
      unfold SelInstance.selCount
      exact Finset.card_pos.mpr ⟨p, by simp⟩
    omega
  let bad : Fin I.n → Prop := fun p => ∃ ℓ, (mn p (σ p) : ℝ) * K ≤ mn p ℓ
  have hbest : ∀ p, ∃ ℓ, ∀ ℓ', mn p ℓ' ≤ mn p ℓ := by
    intro p
    obtain ⟨ℓ, -, hℓ⟩ := Finset.exists_max_image Finset.univ (fun ℓ => mn p ℓ)
      Finset.univ_nonempty
    exact ⟨ℓ, fun ℓ' => hℓ ℓ' (Finset.mem_univ _)⟩
  choose best hbest using hbest
  let σ' : Fin I.n → Fin I.ψ := fun p => if bad p then best p else σ p
  refine ⟨σ', ?_, ?_⟩
  · intro i j hj
    -- split the points
    have hsplit : I.selCount v σ' i j ≤ I.selCount v σ i j +
        (Finset.univ.filter (fun p => bad p ∧ v p (best p) i = j)).card := by
      unfold SelInstance.selCount
      calc (Finset.univ.filter (fun p => v p (σ' p) i = j)).card
          ≤ ((Finset.univ.filter (fun p => v p (σ p) i = j)) ∪
              (Finset.univ.filter (fun p => bad p ∧ v p (best p) i = j))).card := by
            apply Finset.card_le_card
            intro p hp
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hp ⊢
            by_cases hbp : bad p
            · right; simp only [σ', hbp, if_true] at hp; exact ⟨hbp, hp⟩
            · left; simp only [σ', hbp, if_false] at hp; exact hp
        _ ≤ _ := Finset.card_union_le _ _
    set T := (Finset.univ ×ˢ Finset.Icc (b / 2) b).filter
      (fun x : Fin I.d × ℕ => K * (c x.1 x.2 : ℝ) ≤ c i j) with hT
    have hmov : (Finset.univ.filter (fun p => bad p ∧ v p (best p) i = j)) ⊆
        T.biUnion (fun x => Finset.univ.filter (fun p => v p (σ p) x.1 = x.2)) := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      obtain ⟨⟨ℓ, hℓ⟩, hpj⟩ := hp
      obtain ⟨i', -, hi'⟩ := Finset.exists_mem_eq_inf' (s := Finset.univ) Finset.univ_nonempty
        (fun i => c i (v p (σ p) i))
      rw [Finset.mem_biUnion]
      refine ⟨(i', v p (σ p) i'), ?_, by simp⟩
      simp only [hT, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
        Finset.mem_Icc]
      refine ⟨hv p (σ p) i', ?_⟩
      have e1 : (mn p (σ p) : ℝ) = c i' (v p (σ p) i') := by
        simp only [mn]; rw [hi']
      have e2 : (mn p ℓ : ℝ) ≤ mn p (best p) := by exact_mod_cast hbest p ℓ
      have e3 : mn p (best p) ≤ c i j := by
        simp only [mn]
        rw [← hpj]
        exact Finset.inf'_le _ (Finset.mem_univ i)
      have e3' : (mn p (best p) : ℝ) ≤ c i j := by exact_mod_cast e3
      rw [← e1]; linarith
    have hcardmov : ((Finset.univ.filter (fun p => bad p ∧ v p (best p) i = j)).card : ℝ) ≤
        ∑ x ∈ T, (I.selCount v σ x.1 x.2 : ℝ) := by
      have := (Finset.card_le_card hmov).trans Finset.card_biUnion_le
      exact_mod_cast this
    have hterm : ∀ x ∈ T, (I.selCount v σ x.1 x.2 : ℝ) ≤ c i j / K := by
      intro x hx
      simp only [hT, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
        Finset.mem_Icc] at hx
      have h1 : (I.selCount v σ x.1 x.2 : ℝ) ≤ c x.1 x.2 := by
        exact_mod_cast hcσ x.1 x.2 hx.1.2
      rw [le_div_iff₀ hKpos]; nlinarith
    have hsumT : ∑ x ∈ T, (I.selCount v σ x.1 x.2 : ℝ) ≤ T.card * (c i j / K) := by
      have := Finset.sum_le_sum hterm
      simpa [Finset.sum_const, nsmul_eq_mul] using this
    have hTcard : (T.card : ℝ) ≤ I.d * b := by
      have h1 : T.card ≤ (Finset.univ ×ˢ Finset.Icc (b / 2) b).card := Finset.card_filter_le _ _
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, Nat.card_Icc] at h1
      have h2 : b + 1 - b / 2 ≤ b := by omega
      have h3 : T.card ≤ I.d * b := h1.trans (Nat.mul_le_mul_left _ h2)
      exact_mod_cast h3
    have hcij : (0:ℝ) ≤ c i j := by positivity
    have hfin : (T.card : ℝ) * (c i j / K) ≤ ε * c i j := by
      calc (T.card : ℝ) * (c i j / K) ≤ (I.d * b) * (c i j / K) :=
            mul_le_mul_of_nonneg_right hTcard (by positivity)
        _ = ε * c i j := by
          rw [hK]; field_simp
    have hσc : (I.selCount v σ i j : ℝ) ≤ c i j := by exact_mod_cast hcσ i j hj
    have hsp : (I.selCount v σ' i j : ℝ) ≤ I.selCount v σ i j +
        ((Finset.univ.filter (fun p => bad p ∧ v p (best p) i = j)).card : ℝ) := by
      exact_mod_cast hsplit
    linarith
  · intro p ℓ hle
    rw [← cast_inf'_real, ← cast_inf'_real] at hle
    change (mn p (σ' p) : ℝ) * K ≤ mn p ℓ at hle
    by_cases hbp : bad p
    · have hs : σ' p = best p := by simp only [σ', hbp, if_true]
      rw [hs] at hle
      obtain ⟨ℓ0, hℓ0⟩ := hbp
      have e2 : (mn p ℓ : ℝ) ≤ mn p (best p) := by exact_mod_cast hbest p ℓ
      have e4 : (mn p (σ p) : ℝ) ≤ mn p (best p) := by exact_mod_cast hbest p (σ p)
      have e5 : (1:ℝ) ≤ mn p (σ p) := by exact_mod_cast hmn1 p
      nlinarith
    · have hs : σ' p = σ p := by simp only [σ', hbp, if_false]
      rw [hs] at hle
      exact hbp ⟨ℓ, hle⟩
