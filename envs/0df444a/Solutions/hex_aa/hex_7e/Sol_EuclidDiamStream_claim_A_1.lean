-- Prove2me | solution 1 for EuclidDiamStream.claim_A_1
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T10:25:18.941332+00:00
-- url     : https://prove2.me/submissions/b7c1c479-ab31-4f42-bf5d-5fdabd6817a2

import Mathlib
import Definitions.hex_ed.hex_44.Def_EuclidDiamStream_hardDist
import Definitions.hex_23.hex_45.Def_EuclidDiamStream_IsLinearSketch

section
namespace EuclidDiamStream.Dev.A1

open EuclidDiamStream
open Classical

lemma card_hamBall {d : ℕ} (x : Cube d) (τ : ℕ) :
    (hamBall x τ).card = ∑ j ∈ Finset.range (τ + 1), d.choose j := by
  have h1 : (hamBall x τ).card =
      ((Finset.range (τ+1)).biUnion
        (fun j => (Finset.univ : Finset (Fin d)).powersetCard j)).card := by
    refine Finset.card_bij' (fun z _ => Finset.univ.filter (fun i => x i ≠ z i))
      (fun S _ => fun i => if i ∈ S then !(x i) else x i) ?_ ?_ ?_ ?_
    · intro z hz
      simp only [hamBall, Finset.mem_filter, Finset.mem_univ, true_and, ham, hammingDist] at hz
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard]
      exact ⟨_, Nat.lt_succ_of_le hz, Finset.subset_univ _, rfl⟩
    · intro S hS
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard] at hS
      obtain ⟨j, hj, -, hc⟩ := hS
      simp only [hamBall, Finset.mem_filter, Finset.mem_univ, true_and, ham, hammingDist]
      have : (Finset.univ.filter (fun i => x i ≠ if i ∈ S then !(x i) else x i)) = S := by
        ext i
        by_cases hi : i ∈ S <;> simp [hi]
      rw [this]; omega
    · intro z _
      funext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      cases hx : x i <;> cases hz : z i <;> simp
    · intro S _
      ext i
      by_cases hi : i ∈ S <;> simp [hi]
  rw [h1, Finset.card_biUnion]
  · exact Finset.sum_congr rfl (fun j _ => by simp)
  · intro i _ j _ hij
    exact Finset.pairwise_disjoint_powersetCard _ hij

lemma card_hamBall_le (n : ℕ) (c : ℝ) (hd : 0 < hardDim n c) (x : Cube (hardDim n c)) :
    1 + (hamBall x (hardTau n c)).card ≤ n := by
  rw [card_hamBall]
  set S : Set ℕ := {d : ℕ | 0 < d ∧
    1 + ∑ j ∈ Finset.range (⌊(d : ℝ) / (12 * c ^ 2)⌋₊ + 1), d.choose j ≤ n} with hS
  have he : hardDim n c = sSup S := rfl
  have hne : S.Nonempty := by
    rcases S.eq_empty_or_nonempty with h | h
    · rw [he, h] at hd; simp at hd
    · exact h
  have hbdd : BddAbove S := by
    by_contra h
    rw [he, Nat.sSup_of_not_bddAbove h] at hd
    exact lt_irrefl 0 hd
  have hmem := Nat.sSup_mem hne hbdd
  rw [← he] at hmem
  exact hmem.2

noncomputable def sg {d : ℕ} (x y : Cube d) (i : Fin d) : ℝ := if x i ≠ y i then 1 else -1

lemma sum_sg {d : ℕ} (x y : Cube d) : ∑ i, sg x y i = 2 * (ham x y : ℝ) - d := by
  have h : ∀ i, sg x y i = 2 * (if x i ≠ y i then (1:ℝ) else 0) - 1 := by
    intro i; unfold sg; split <;> norm_num
  simp only [h]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole]
  simp [ham, hammingDist]

lemma sum_sg_sq {d : ℕ} (x : Cube d) :
    ∑ y : Cube d, (2 * (ham x y : ℝ) - d) ^ 2 = (d : ℝ) * 2 ^ d := by
  have h1 : ∀ i j : Fin d, ∑ y : Cube d, sg x y i * sg x y j = if i = j then (2:ℝ)^d else 0 := by
    intro i j
    split
    · rename_i h
      subst h
      have : ∀ y : Cube d, sg x y i * sg x y i = 1 := by
        intro y; unfold sg; split <;> norm_num
      simp [this]
    · rename_i h
      let f : Cube d → Cube d := fun y => Function.update y i (!(y i))
      have hf : Function.Involutive f := by
        intro y
        funext k
        by_cases hk : k = i
        · subst hk; simp [f]
        · simp [f, hk]
      have e := Equiv.sum_comp (hf.toPerm f) (fun y => sg x y i * sg x y j)
      have e2 : ∀ y, sg x (f y) i * sg x (f y) j = -(sg x y i * sg x y j) := by
        intro y
        have a : sg x (f y) i = - sg x y i := by
          unfold sg
          have : f y i = !(y i) := by simp [f]
          rw [this]
          cases x i <;> cases y i <;> simp
        have b : sg x (f y) j = sg x y j := by
          unfold sg
          have : f y j = y j := by simp [f, Ne.symm h]
          rw [this]
        rw [a, b]; ring
      simp only [Function.Involutive.coe_toPerm, e2, Finset.sum_neg_distrib] at e
      linarith
  calc ∑ y : Cube d, (2 * (ham x y : ℝ) - d) ^ 2
      = ∑ y : Cube d, ∑ i, ∑ j, sg x y i * sg x y j := by
        refine Finset.sum_congr rfl (fun y _ => ?_)
        rw [← sum_sg, sq, Finset.sum_mul_sum]
    _ = ∑ i, ∑ j, ∑ y : Cube d, sg x y i * sg x y j := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
    _ = (d : ℝ) * 2 ^ d := by
        simp only [h1, Finset.sum_ite_eq, Finset.mem_univ, if_true]
        simp

lemma card_near {d : ℕ} (hd : 0 < d) (x : Cube d) :
    ((Finset.univ.filter (fun y : Cube d => (ham x y : ℝ) < d / 3)).card : ℝ) ≤ 9 / d * 2 ^ d := by
  set F := Finset.univ.filter (fun y : Cube d => (ham x y : ℝ) < d / 3) with hF
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have h1 : (F.card : ℝ) * ((d:ℝ)/3)^2 ≤ (d : ℝ) * 2 ^ d := by
    rw [← sum_sg_sq x]
    calc (F.card : ℝ) * ((d:ℝ)/3)^2 = ∑ _y ∈ F, ((d:ℝ)/3)^2 := by simp
      _ ≤ ∑ y ∈ F, (2 * (ham x y : ℝ) - d) ^ 2 := by
        refine Finset.sum_le_sum (fun y hy => ?_)
        have hy' : (ham x y : ℝ) < d / 3 := (Finset.mem_filter.mp hy).2
        have : (d:ℝ)/3 ≤ d - 2 * (ham x y : ℝ) := by linarith
        have h0 : (0:ℝ) ≤ d/3 := by positivity
        nlinarith
      _ ≤ ∑ y, (2 * (ham x y : ℝ) - d) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
  rw [div_mul_eq_mul_div, le_div_iff₀ hd']
  have : (F.card : ℝ) * d * d ≤ (9 * 2^d) * d := by nlinarith
  exact le_of_mul_le_mul_right this hd'

lemma embed_inj {d Δ : ℕ} (hΔ : 1 ≤ Δ) : Function.Injective (embed (d := d) Δ) := by
  intro a b h
  funext i
  have hi := congrArg Fin.val (congrFun h i)
  have h1 : ((1 : Fin (Δ+1)) : ℕ) = 1 := by
    rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  unfold embed at hi
  cases ha : a i <;> cases hb : b i <;> simp [ha, hb, h1] at hi ⊢ <;> omega

lemma euclid_embed {d Δ : ℕ} (hΔ : 1 ≤ Δ) (a b : Cube d) :
    euclidDist (embed Δ a) (embed Δ b) = Real.sqrt (ham a b) := by
  unfold euclidDist
  congr 1
  have h2 : 1 % (Δ+1) = 1 := Nat.mod_eq_of_lt (by omega)
  have : ∀ i, ((((embed Δ a) i : ℕ) : ℝ) - (((embed Δ b) i : ℕ) : ℝ)) ^ 2
      = if a i ≠ b i then (1:ℝ) else 0 := by
    intro i
    unfold embed
    cases ha : a i <;> cases hb : b i <;> simp [h2]
  simp only [this]
  rw [Finset.sum_boole]
  rfl

lemma vec_ball {d K Δ τ P : ℕ} (hΔ : 1 ≤ Δ) (x y : Cube d) (b : Bool) (w : Cube d → Fin K)
    (u : Cube d) (hu : ham x u ≤ τ) :
    hardVec Δ τ P x y b w (embed Δ u) = ((w u : ℕ) : ℤ) + 1 := by
  have h : ∃ z, embed Δ z = embed Δ u ∧ ham x z ≤ τ := ⟨u, rfl, hu⟩
  unfold hardVec
  rw [dif_pos h]
  have : h.choose = u := embed_inj hΔ h.choose_spec.1
  rw [this]

lemma vec_off {d K Δ τ P : ℕ} (x y : Cube d) (b : Bool) (w : Cube d → Fin K)
    (p : Point d Δ) (hp : ¬ ∃ z, embed Δ z = p ∧ ham x z ≤ τ) :
    hardVec Δ τ P x y b w p = if p = embed Δ y ∧ b = true then (P : ℤ) else 0 := by
  unfold hardVec
  rw [dif_neg hp]

lemma mem_ball {d : ℕ} (x z : Cube d) (τ : ℕ) : z ∈ hamBall x τ ↔ ham x z ≤ τ := by
  simp [hamBall]

lemma gap_false {n : ℕ} {c : ℝ} {Δ K P : ℕ} (hc : 1 < c) (hΔ : 1 ≤ Δ) (hd : 0 < hardDim n c)
    (x y : Cube (hardDim n c)) (w : Cube (hardDim n c) → Fin K) :
    diamGap (hardScale n c) c n (hardVec Δ (hardTau n c) P x y false w) = some false := by
  set v := hardVec Δ (hardTau n c) P x y false w with hv
  have hsupp : supp v ⊆ (hamBall x (hardTau n c)).image (embed Δ) := by
    intro p hp
    simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    by_cases h : ∃ z, embed Δ z = p ∧ ham x z ≤ hardTau n c
    · obtain ⟨z, hz, hz'⟩ := h
      exact Finset.mem_image.mpr ⟨z, (mem_ball _ _ _).mpr hz', hz⟩
    · rw [hv, vec_off x y false w p h] at hp
      simp at hp
  have hcard : (supp v).card ≤ n := by
    have := card_hamBall_le n c hd x
    have := (Finset.card_le_card hsupp).trans Finset.card_image_le
    omega
  have hτ : (hardTau n c : ℝ) ≤ (hardDim n c : ℝ) / (12 * c^2) :=
    Nat.floor_le (by positivity)
  have hdiam : diam v ≤ hardScale n c := by
    unfold diam
    apply Real.sSup_le
    · rintro r ⟨⟨p, q⟩, hpq, rfl⟩
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe] at hpq
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (hsupp hpq.1)
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp (hsupp hpq.2)
      rw [mem_ball] at ha hb
      simp only
      rw [euclid_embed hΔ]
      have hab : ham a b ≤ 2 * hardTau n c := by
        have := hammingDist_triangle a x b
        rw [hammingDist_comm a x] at this
        unfold ham at ha hb ⊢
        omega
      have hab' : (ham a b : ℝ) ≤ 2 * (hardTau n c : ℝ) := by exact_mod_cast hab
      unfold hardScale
      have hc0 : (0:ℝ) < c := by linarith
      have e : Real.sqrt (hardDim n c) / (c * Real.sqrt 3)
          = Real.sqrt ((hardDim n c : ℝ) / (3 * c^2)) := by
        rw [Real.sqrt_div (Nat.cast_nonneg _), Real.sqrt_mul (by norm_num), Real.sqrt_sq hc0.le,
          mul_comm]
      rw [e]
      apply Real.sqrt_le_sqrt
      refine hab'.trans ?_
      have : 2 * ((hardDim n c : ℝ) / (12 * c^2)) ≤ (hardDim n c : ℝ) / (3 * c^2) := by
        have h0 : (0:ℝ) ≤ (hardDim n c : ℝ) / (c^2) := by positivity
        have e1 : (hardDim n c : ℝ) / (12 * c^2) = (hardDim n c : ℝ) / (c^2) / 12 := by
          rw [div_div, mul_comm]
        have e2 : (hardDim n c : ℝ) / (3 * c^2) = (hardDim n c : ℝ) / (c^2) / 3 := by
          rw [div_div, mul_comm]
        rw [e1, e2]; linarith
      linarith
    · unfold hardScale
      have : (0:ℝ) < c := by linarith
      positivity
  unfold diamGap
  rw [if_pos ⟨hdiam, hcard⟩]

lemma gap_true {n : ℕ} {c : ℝ} {Δ K P : ℕ} (hc : 1 < c) (hΔ : 1 ≤ Δ) (hd : 0 < hardDim n c)
    (hP : 0 < P)
    (x y : Cube (hardDim n c)) (w : Cube (hardDim n c) → Fin K)
    (hxy : (hardDim n c : ℝ) / 3 ≤ ham x y) (hτxy : hardTau n c < ham x y) :
    diamGap (hardScale n c) c n (hardVec Δ (hardTau n c) P x y true w) = some true := by
  set v := hardVec Δ (hardTau n c) P x y true w with hv
  have hsupp : supp v ⊆ insert (embed Δ y) ((hamBall x (hardTau n c)).image (embed Δ)) := by
    intro p hp
    simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    by_cases h : ∃ z, embed Δ z = p ∧ ham x z ≤ hardTau n c
    · obtain ⟨z, hz, hz'⟩ := h
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨z, (mem_ball _ _ _).mpr hz', hz⟩)
    · rw [hv, vec_off x y true w p h] at hp
      by_cases hp' : p = embed Δ y
      · rw [hp']; exact Finset.mem_insert_self _ _
      · simp [hp'] at hp
  have hcard : (supp v).card ≤ n := by
    have h1 := card_hamBall_le n c hd x
    have h2 := (Finset.card_le_card hsupp).trans (Finset.card_insert_le _ _)
    have h3 := Finset.card_image_le (s := hamBall x (hardTau n c)) (f := embed (d := hardDim n c) Δ)
    omega
  have hxx : ham x x ≤ hardTau n c := by simp [ham]
  have hxs : embed Δ x ∈ supp v := by
    simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hv, vec_ball hΔ x y true w x hxx]
    positivity
  have hys : embed Δ y ∈ supp v := by
    simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and]
    have : ¬ ∃ z, embed Δ z = embed Δ y ∧ ham x z ≤ hardTau n c := by
      rintro ⟨z, hz, hz'⟩
      rw [embed_inj hΔ hz] at hz'
      omega
    rw [hv, vec_off x y true w _ this, if_pos ⟨rfl, rfl⟩]
    exact_mod_cast hP.ne'
  have hdiam : Real.sqrt ((hardDim n c : ℝ) / 3) ≤ diam v := by
    unfold diam
    refine le_trans (Real.sqrt_le_sqrt hxy) ?_
    rw [← euclid_embed hΔ]
    refine le_csSup ?_ ?_
    · exact ((Finset.finite_toSet _).image _).bddAbove
    · refine ⟨(embed Δ x, embed Δ y), ?_, rfl⟩
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe]
      exact ⟨hxs, hys⟩
  have hc0 : (0:ℝ) < c := by linarith
  have hcr : c * hardScale n c = Real.sqrt ((hardDim n c : ℝ) / 3) := by
    unfold hardScale
    rw [Real.sqrt_div (Nat.cast_nonneg _)]
    field_simp
  have hr : 0 < hardScale n c := by
    unfold hardScale
    have : (0:ℝ) < hardDim n c := by exact_mod_cast hd
    positivity
  have hlt : hardScale n c < diam v := by
    refine lt_of_lt_of_le ?_ hdiam
    rw [← hcr]
    nlinarith
  unfold diamGap
  rw [if_neg (fun h => absurd h.1 (not_le.mpr hlt)), if_pos ⟨hcr ▸ hdiam, hcard⟩]

end EuclidDiamStream.Dev.A1

namespace EuclidDiamStream

open EuclidDiamStream.Dev.A1

open Classical in
theorem chk_claim_A_1 (δ : ℝ) (hδ : 0 < δ) :
    ∃ d₀ : ℕ, ∀ (n : ℕ) (c : ℝ) (Δ : ℕ), 2 ≤ n → 1 < c → 1 ≤ Δ → d₀ ≤ hardDim n c →
      ∀ (P U : ℕ+) (Q : ℕ), 1 ≤ Q → 2 * Q < (P : ℕ) * (U : ℕ) →
        (99 / 100 : ℝ) ≤ (1 - 2 * (Q : ℝ) / ((P : ℕ) * (U : ℕ) : ℝ)) ^ (n - 1) →
      ∀ (s lam : ℕ) (T : Matrix (Fin s) (Point (hardDim n c) Δ) ℤ) (Dec : (Fin s → ℤ) → Bool),
        IsLinearSketch T lam → hardError n c Δ P U T Dec ≤ ENNReal.ofReal δ →
        (1 - 4 * δ) * 4 ^ hardDim n c ≤
          (((Finset.univ : Finset (Cube (hardDim n c) × Cube (hardDim n c))).filter (fun p =>
              (∀ z : Point (hardDim n c) Δ → ℤ,
                z (embed Δ p.2) = ((P : ℕ) : ℤ) →
                (∀ u, |z u| ≤ (Q : ℤ)) →
                (∀ u, (∀ w ∈ hamBall p.1 (hardTau n c), u ≠ embed Δ w) → u ≠ embed Δ p.2 → z u = 0) →
                T.mulVec z ≠ 0) ∧
              hardTau n c < ham p.1 p.2)).card : ℝ) := by
  refine ⟨max ⌈9 / δ⌉₊ 1, ?_⟩
  intro n c Δ hn hc hΔ hd₀ P U Q hQ hQM h99 s lam T Dec _ herr
  have hd : 0 < hardDim n c := lt_of_lt_of_le Nat.one_pos ((le_max_right _ _).trans hd₀)
  have hd9 : 9 / δ ≤ (hardDim n c : ℝ) := by
    refine (Nat.le_ceil _).trans ?_
    exact_mod_cast (le_max_left _ _).trans hd₀
  set M := (P : ℕ) * (U : ℕ) with hM
  have hMpos : 0 < M := Nat.mul_pos P.pos U.pos
  have hMr : ((P : ℕ) * (U : ℕ) : ℝ) = (M : ℝ) := by rw [hM, Nat.cast_mul]
  rw [hMr] at h99
  set good := (Finset.univ : Finset (Cube (hardDim n c) × Cube (hardDim n c))).filter (fun p =>
              (∀ z : Point (hardDim n c) Δ → ℤ,
                z (embed Δ p.2) = ((P : ℕ) : ℤ) →
                (∀ u, |z u| ≤ (Q : ℤ)) →
                (∀ u, (∀ w ∈ hamBall p.1 (hardTau n c), u ≠ embed Δ w) → u ≠ embed Δ p.2 → z u = 0) →
                T.mulVec z ≠ 0) ∧
              hardTau n c < ham p.1 p.2) with hgood
  have h4 : (Fintype.card (Cube (hardDim n c) × Cube (hardDim n c)) : ℝ) = 4 ^ hardDim n c := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    push_cast
    rw [← mul_pow]; norm_num
  have h4pos : (0:ℝ) < 4 ^ hardDim n c := by positivity
  by_cases hbig : 1 ≤ 4 * δ
  · refine le_trans ?_ (Nat.cast_nonneg _)
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) h4pos.le
  replace hbig : 4 * δ < 1 := not_le.mp hbig
  -- the far pairs and the witness pairs
  set near := (Finset.univ : Finset (Cube (hardDim n c) × Cube (hardDim n c))).filter
    (fun p => (ham p.1 p.2 : ℝ) < (hardDim n c : ℝ) / 3) with hnear
  set Wit : Cube (hardDim n c) → Cube (hardDim n c) → (Point (hardDim n c) Δ → ℤ) → Prop :=
    fun x y z => z (embed Δ y) = ((P : ℕ) : ℤ) ∧ (∀ u, |z u| ≤ (Q : ℤ)) ∧
      (∀ u, (∀ w ∈ hamBall x (hardTau n c), u ≠ embed Δ w) → u ≠ embed Δ y → z u = 0) ∧
      T.mulVec z = 0 with hWit
  set SL := (Finset.univ : Finset (Cube (hardDim n c) × Cube (hardDim n c))).filter
    (fun p => (∃ z, Wit p.1 p.2 z) ∧ (hardDim n c : ℝ) / 3 ≤ ham p.1 p.2) with hSL
  have hτlt : ∀ x y : Cube (hardDim n c), (hardDim n c : ℝ) / 3 ≤ ham x y →
      hardTau n c < ham x y := by
    intro x y h
    have hτ : (hardTau n c : ℝ) ≤ (hardDim n c : ℝ) / (12 * c^2) := Nat.floor_le (by positivity)
    have h12 : (hardDim n c : ℝ) / (12 * c^2) ≤ (hardDim n c : ℝ) / 12 := by
      apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by norm_num)
      nlinarith
    have hdr : (0:ℝ) < hardDim n c := by exact_mod_cast hd
    have : (hardTau n c : ℝ) < ham x y := by linarith
    exact_mod_cast this
  have hcover : (Finset.univ : Finset (Cube (hardDim n c) × Cube (hardDim n c))) ⊆
      good ∪ (near ∪ SL) := by
    intro p _
    rw [Finset.mem_union, Finset.mem_union]
    by_cases h : (ham p.1 p.2 : ℝ) < (hardDim n c : ℝ) / 3
    · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    · replace h := not_lt.mp h
      by_cases hw : ∃ z, Wit p.1 p.2 z
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw, h⟩))
      · refine Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hτlt _ _ h⟩)
        intro z h1 h2 h3 h0
        exact hw ⟨z, h1, h2, h3, h0⟩
  have hnearle : (near.card : ℝ) ≤ δ * 4 ^ hardDim n c := by
    have h1 : near.card = ∑ x : Cube (hardDim n c),
        (Finset.univ.filter (fun y : Cube (hardDim n c) =>
          (ham x y : ℝ) < (hardDim n c : ℝ) / 3)).card := by
      rw [hnear, Finset.card_filter, Fintype.sum_prod_type]
      exact Finset.sum_congr rfl (fun x _ => (Finset.card_filter _ _).symm)
    rw [h1, Nat.cast_sum]
    refine le_trans (Finset.sum_le_sum (fun x _ => card_near hd x)) ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h2 : (Fintype.card (Cube (hardDim n c)) : ℝ) = 2 ^ hardDim n c := by simp
    rw [h2]
    have h3 : (9:ℝ) / hardDim n c ≤ δ := by
      have hdr : (0:ℝ) < hardDim n c := by exact_mod_cast hd
      rw [div_le_iff₀ hdr]
      rw [div_le_iff₀ hδ] at hd9
      linarith
    have h5 : (4:ℝ) ^ hardDim n c = 2 ^ hardDim n c * 2 ^ hardDim n c := by
      rw [← mul_pow]; norm_num
    rw [h5]
    have := mul_le_mul_of_nonneg_left h3
      (show (0:ℝ) ≤ 2 ^ hardDim n c * 2 ^ hardDim n c by positivity)
    linarith
  have hSLle : (SL.card : ℝ) ≤ 3 * δ * 4 ^ hardDim n c := by
    by_contra hcon
    replace hcon := not_le.mp hcon
    -- count erroneous draws
    have : Nonempty (Fin M) := ⟨⟨0, hMpos⟩⟩
    set f : Cube (hardDim n c) × Cube (hardDim n c) × Bool × (Cube (hardDim n c) → Fin M) →
        (Point (hardDim n c) Δ → ℤ) :=
      fun t => hardVec Δ (hardTau n c) (P : ℕ) t.1 t.2.1 t.2.2.1 t.2.2.2 with hf
    set E := Finset.univ.filter (fun t => some (Dec (T.mulVec (f t))) ≠
      diamGap (hardScale n c) c n (f t)) with hE
    set I : Finset (Fin M) := Finset.univ.filter (fun k => Q ≤ (k:ℕ) ∧ (k:ℕ) + Q < M) with hI
    set G : Cube (hardDim n c) → Finset (Cube (hardDim n c) → Fin M) :=
      fun x => Fintype.piFinset (fun u => if u ∈ hamBall x (hardTau n c) then I else Finset.univ)
      with hG
    set D := SL.sigma (fun p => G p.1) with hD
    have hz : ∀ p ∈ SL, ∃ z, Wit p.1 p.2 z := fun p hp => (Finset.mem_filter.mp hp).2.1
    choose! z hz using hz
    have hex : ∀ a ∈ D, ∃ w' : Cube (hardDim n c) → Fin M,
        (∀ u, ((w' u : ℕ) : ℤ) = ((a.2 u : ℕ) : ℤ) +
          (if u ∈ hamBall a.1.1 (hardTau n c) then z a.1 (embed Δ u) else 0)) := by
      intro a ha
      obtain ⟨hp, hw⟩ := Finset.mem_sigma.mp ha
      have : ∀ u, ∃ k : Fin M, ((k : ℕ) : ℤ) = ((a.2 u : ℕ) : ℤ) +
          (if u ∈ hamBall a.1.1 (hardTau n c) then z a.1 (embed Δ u) else 0) := by
        intro u
        by_cases hu : u ∈ hamBall a.1.1 (hardTau n c)
        · have hwu := Fintype.mem_piFinset.mp hw u
          rw [if_pos hu] at hwu
          obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hwu).2
          have hb := abs_le.mp ((hz _ hp).2.1 (embed Δ u))
          rw [if_pos hu]
          refine ⟨⟨(((a.2 u : ℕ) : ℤ) + z a.1 (embed Δ u)).toNat, by omega⟩, ?_⟩
          show (((((a.2 u : ℕ) : ℤ) + z a.1 (embed Δ u)).toNat : ℕ) : ℤ) = _
          omega
        · exact ⟨a.2 u, by rw [if_neg hu, add_zero]⟩
      choose k hk using this
      exact ⟨k, hk⟩
    choose! sh hsh using hex
    set φ : (Σ _ : Cube (hardDim n c) × Cube (hardDim n c), Cube (hardDim n c) → Fin M) →
        Cube (hardDim n c) × Cube (hardDim n c) × Bool × (Cube (hardDim n c) → Fin M) :=
      fun a => if Dec (T.mulVec (f (a.1.1, a.1.2, false, a.2))) = true
        then (a.1.1, a.1.2, false, a.2) else (a.1.1, a.1.2, true, sh a) with hφ
    have hmaps : ∀ a ∈ D, φ a ∈ E := by
      intro a ha
      obtain ⟨hp, hw⟩ := Finset.mem_sigma.mp ha
      have hfar := (Finset.mem_filter.mp hp).2.2
      have hτ := hτlt _ _ hfar
      rw [hE, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have g0 : diamGap (hardScale n c) c n (f (a.1.1, a.1.2, false, a.2)) = some false :=
        gap_false hc hΔ hd _ _ _
      have g1 : diamGap (hardScale n c) c n (f (a.1.1, a.1.2, true, sh a)) = some true :=
        gap_true hc hΔ hd P.pos _ _ _ hfar hτ
      simp only [hφ]
      split
      · rename_i h
        rw [g0, h]; decide
      · rename_i h
        have hv : f (a.1.1, a.1.2, true, sh a) = f (a.1.1, a.1.2, false, a.2) + z a.1 := by
          funext q
          simp only [hf, Pi.add_apply]
          by_cases hq : ∃ u, embed Δ u = q ∧ ham a.1.1 u ≤ hardTau n c
          · obtain ⟨u, rfl, hu⟩ := hq
            rw [vec_ball hΔ _ _ _ _ u hu, vec_ball hΔ _ _ _ _ u hu, hsh a ha u,
              if_pos ((mem_ball _ _ _).mpr hu)]
            ring
          · rw [vec_off _ _ _ _ q hq, vec_off _ _ _ _ q hq]
            by_cases hqy : q = embed Δ a.1.2
            · subst hqy
              rw [(hz _ hp).1]
              simp
            · have : z a.1 q = 0 := by
                refine (hz _ hp).2.2.1 q (fun u hu h => hq ⟨u, h.symm, ?_⟩) hqy
                exact (mem_ball _ _ _).mp hu
              simp [hqy, this]
        have hT : T.mulVec (f (a.1.1, a.1.2, true, sh a))
            = T.mulVec (f (a.1.1, a.1.2, false, a.2)) := by
          rw [hv, Matrix.mulVec_add, (hz _ hp).2.2.2, add_zero]
        rw [g1, hT, Bool.eq_false_iff.mpr h]; decide
    have hinj : Set.InjOn φ D := by
      intro a ha b hb hab
      have key : a.1 = b.1 ∧ a.2 = b.2 := by
        simp only [hφ] at hab
        split at hab <;> split at hab <;> simp only [Prod.mk.injEq] at hab
        · exact ⟨Prod.ext hab.1 hab.2.1, hab.2.2.2⟩
        · exact absurd hab.2.2.1 (by decide)
        · exact absurd hab.2.2.1 (by decide)
        · have h1 : a.1 = b.1 := Prod.ext hab.1 hab.2.1
          refine ⟨h1, ?_⟩
          funext u
          have ea := hsh a ha u
          have eb := hsh b hb u
          rw [hab.2.2.2, eb, h1] at ea
          have : ((b.2 u : ℕ) : ℤ) = ((a.2 u : ℕ) : ℤ) := by linarith
          exact Fin.ext (by exact_mod_cast this.symm)
      obtain ⟨a1, a2⟩ := a
      obtain ⟨b1, b2⟩ := b
      obtain ⟨h1, h2⟩ := key
      simp only at h1 h2
      subst h1; subst h2; rfl
    have hDE : D.card ≤ E.card := Finset.card_le_card_of_injOn φ hmaps hinj
    have hIcard : M - 2 * Q ≤ I.card := by
      have : (Finset.Ico Q (M - Q)).card ≤ I.card := by
        refine Finset.card_le_card_of_surjOn (fun k : Fin M => (k:ℕ)) ?_
        intro k hk
        rw [Finset.coe_Ico, Set.mem_Ico] at hk
        refine ⟨⟨k, by omega⟩, ?_, rfl⟩
        rw [Finset.mem_coe, hI, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        show Q ≤ k ∧ k + Q < M
        omega
      rw [Nat.card_Ico] at this
      omega
    have hMR : (0:ℝ) < M := by exact_mod_cast hMpos
    set q : ℝ := 1 - 2 * (Q : ℝ) / (M : ℝ) with hq
    have hq0 : 0 ≤ q := by
      rw [hq, sub_nonneg, div_le_one hMR]
      exact_mod_cast hQM.le
    have hq1 : q ≤ 1 := by
      rw [hq]
      have : (0:ℝ) ≤ 2 * (Q : ℝ) / (M : ℝ) := by positivity
      linarith
    have hqM : q * M ≤ (I.card : ℝ) := by
      have h1 : q * M = ((M - 2 * Q : ℕ) : ℝ) := by
        rw [Nat.cast_sub hQM.le, hq]
        push_cast
        field_simp
      rw [h1]; exact_mod_cast hIcard
    set N := Fintype.card (Cube (hardDim n c)) with hN
    have hGcard : ∀ x, (99/100 : ℝ) * (M:ℝ) ^ N ≤ ((G x).card : ℝ) := by
      intro x
      set B := hamBall x (hardTau n c) with hB
      have h1 : (G x).card = I.card ^ B.card * M ^ (N - B.card) := by
        rw [hG]
        simp only [Fintype.card_piFinset, ← hB]
        have : ∀ u : Cube (hardDim n c), (if u ∈ B then I else Finset.univ).card
            = if u ∈ B then I.card else M := by
          intro u; split <;> simp
        simp only [this]
        rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, Finset.filter_mem_eq_inter,
          Finset.univ_inter, Finset.filter_notMem_eq_sdiff, Finset.card_univ_sdiff]
      have hBN : B.card ≤ N := Finset.card_le_univ _
      have hBn : B.card ≤ n - 1 := by
        have := card_hamBall_le n c hd x
        rw [← hB] at this
        omega
      have h2 : (99/100 : ℝ) ≤ q ^ B.card := h99.trans (pow_le_pow_of_le_one hq0 hq1 hBn)
      rw [h1]
      push_cast
      calc (99/100 : ℝ) * (M:ℝ) ^ N
          = (99/100 : ℝ) * ((M:ℝ) ^ B.card * (M:ℝ) ^ (N - B.card)) := by
            rw [← pow_add, Nat.add_sub_cancel' hBN]
        _ ≤ q ^ B.card * ((M:ℝ) ^ B.card * (M:ℝ) ^ (N - B.card)) :=
            mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = (q * M) ^ B.card * (M:ℝ) ^ (N - B.card) := by rw [mul_pow]; ring
        _ ≤ (I.card : ℝ) ^ B.card * (M:ℝ) ^ (N - B.card) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg hq0 hMR.le) hqM _)
              (by positivity)
    have hDcard : (SL.card : ℝ) * ((99/100 : ℝ) * (M:ℝ) ^ N) ≤ (D.card : ℝ) := by
      rw [hD, Finset.card_sigma, Nat.cast_sum]
      have := Finset.card_nsmul_le_sum SL (fun p => ((G p.1).card : ℝ))
        ((99/100 : ℝ) * (M:ℝ) ^ N) (fun p _ => hGcard p.1)
      rwa [nsmul_eq_mul] at this
    have hΩcard : (Fintype.card (Cube (hardDim n c) × Cube (hardDim n c) × Bool × (Cube (hardDim n c) → Fin M)) : ℝ) = 4 ^ hardDim n c * 2 * (M:ℝ) ^ N := by
      have : Fintype.card (Cube (hardDim n c) × Cube (hardDim n c) × Bool × (Cube (hardDim n c) → Fin M)) = 2 ^ hardDim n c * (2 ^ hardDim n c * (2 * M ^ N)) := by
        simp [hN]
      rw [this]
      push_cast
      have : (4:ℝ) ^ hardDim n c = 2 ^ hardDim n c * 2 ^ hardDim n c := by
        rw [← mul_pow]; norm_num
      rw [this]; ring
    have herr' : (E.card : ℝ) ≤ δ * (Fintype.card (Cube (hardDim n c) × Cube (hardDim n c) × Bool × (Cube (hardDim n c) → Fin M)) : ℝ) := by
      have h1 : hardError n c Δ P U T Dec
          = (E.card : ENNReal) / (Fintype.card (Cube (hardDim n c) × Cube (hardDim n c) × Bool × (Cube (hardDim n c) → Fin M)) : ENNReal) := by
        unfold hardError hardDist
        rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_uniformOfFintype_apply]
        congr 2
        rw [Fintype.card_of_subtype E]
        intro t
        rw [hE, Finset.mem_filter]
        simp only [Finset.mem_univ, true_and]
        rfl
      rw [h1] at herr
      have hΩpos : (0:ℝ) < (Fintype.card (Cube (hardDim n c) × Cube (hardDim n c) × Bool × (Cube (hardDim n c) → Fin M)) : ℝ) := by
        rw [hΩcard]; positivity
      have h2 : (E.card : ENNReal) / (Fintype.card (Cube (hardDim n c) × Cube (hardDim n c) × Bool × (Cube (hardDim n c) → Fin M)) : ENNReal)
          = ENNReal.ofReal ((E.card : ℝ) / (Fintype.card (Cube (hardDim n c) × Cube (hardDim n c) × Bool × (Cube (hardDim n c) → Fin M)) : ℝ)) := by
        rw [ENNReal.ofReal_div_of_pos hΩpos, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
      rw [h2, ENNReal.ofReal_le_ofReal_iff hδ.le, div_le_iff₀ hΩpos] at herr
      exact herr
    have hDE' : (D.card : ℝ) ≤ (E.card : ℝ) := by exact_mod_cast hDE
    have hfin := (hDcard.trans hDE').trans herr'
    rw [hΩcard] at hfin
    have hMN : (0:ℝ) < (M:ℝ) ^ N := by positivity
    have h6 : (SL.card : ℝ) * (99/100) ≤ δ * (4 ^ hardDim n c * 2) := by
      refine le_of_mul_le_mul_right ?_ hMN
      calc (SL.card : ℝ) * (99/100) * (M:ℝ) ^ N
          = (SL.card : ℝ) * ((99/100) * (M:ℝ) ^ N) := by ring
        _ ≤ δ * (4 ^ hardDim n c * 2 * (M:ℝ) ^ N) := hfin
        _ = δ * (4 ^ hardDim n c * 2) * (M:ℝ) ^ N := by ring
    have : 0 < δ * 4 ^ hardDim n c := mul_pos hδ h4pos
    nlinarith
  have hsum : (4:ℝ) ^ hardDim n c ≤ good.card + (near.card + SL.card) := by
    rw [← h4]
    have h1 := Finset.card_le_card hcover
    rw [Finset.card_univ] at h1
    have h2 := h1.trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left (Finset.card_union_le _ _) _))
    exact_mod_cast h2
  linarith

end EuclidDiamStream
end

theorem solution : type_of% @EuclidDiamStream.chk_claim_A_1 := @EuclidDiamStream.chk_claim_A_1
