-- Prove2me | solution 1 for UnaryParityLifting.Exact.Aux.star_halving
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:11:43.007799+00:00
-- url     : https://prove2.me/submissions/9cb8a688-0e69-441f-bc23-495cfae21f27

import Mathlib

open Finset

namespace HLVHalving

variable {Ω : Type*} [Fintype Ω] {N m : ℕ}

def restr (st : Ω → Finset (Fin m)) (B : Finset (Fin N)) (σ : Fin N → Ω)
    (V : Finset (Fin N × Fin m → ZMod 2)) : Finset (Fin N × Fin m → ZMod 2) :=
  V.filter (fun w => ∀ i' ∈ B, ∀ j, j ∈ st (σ i') → w (i', j) = 0)

def T (st : Ω → Finset (Fin m)) (B : Finset (Fin N)) (σ : Fin N → Ω)
    (V : Finset (Fin N × Fin m → ZMod 2)) : Finset (Fin N) :=
  B.filter (fun i => ∃ w ∈ restr st B σ V, ∃ j, w (i, j) ≠ 0)

def cut (st : Ω → Finset (Fin m)) (i0 : Fin N) (s : Ω)
    (V : Finset (Fin N × Fin m → ZMod 2)) : Finset (Fin N × Fin m → ZMod 2) :=
  V.filter (fun w => ∀ j, j ∈ st s → w (i0, j) = 0)

lemma restr_insert (st : Ω → Finset (Fin m)) (i0 : Fin N) (B : Finset (Fin N))
    (σ : Fin N → Ω) (V : Finset (Fin N × Fin m → ZMod 2)) :
    restr st (insert i0 B) σ V = restr st B σ (cut st i0 (σ i0) V) := by
  ext w
  simp only [restr, cut, mem_filter, mem_insert, forall_eq_or_imp]
  tauto

lemma restr_update (st : Ω → Finset (Fin m)) (i0 : Fin N) (B : Finset (Fin N)) (hi0 : i0 ∉ B)
    (σ : Fin N → Ω) (s : Ω) (V : Finset (Fin N × Fin m → ZMod 2)) :
    restr st B (Function.update σ i0 s) V = restr st B σ V := by
  ext w
  simp only [restr, mem_filter]
  have key : ∀ i' ∈ B, Function.update σ i0 s i' = σ i' := fun i' hi' =>
    Function.update_of_ne (by rintro rfl; exact hi0 hi') _ _
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun i' hi' j hj => h2 i' hi' j (by rw [key i' hi']; exact hj)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun i' hi' j hj => h2 i' hi' j (by rw [← key i' hi']; exact hj)⟩

lemma T_update (st : Ω → Finset (Fin m)) (i0 : Fin N) (B : Finset (Fin N)) (hi0 : i0 ∉ B)
    (σ : Fin N → Ω) (s : Ω) (V : Finset (Fin N × Fin m → ZMod 2)) :
    T st B (Function.update σ i0 s) V = T st B σ V := by
  unfold T; rw [restr_update st i0 B hi0]

lemma split (ν : Ω → ℝ) (hν1 : ∑ ω, ν ω = 1) (i0 : Fin N) (Φ : (Fin N → Ω) → ℝ) :
    ∑ σ : Fin N → Ω, (∏ i, ν (σ i)) * Φ σ =
      ∑ s, ν s * ∑ σ : Fin N → Ω, (∏ i, ν (σ i)) * Φ (Function.update σ i0 s) := by
  classical
  have hP : ∀ σ : Fin N → Ω, ∏ i, ν (σ i) = ν (σ i0) * ∏ i ∈ univ.erase i0, ν (σ i) :=
    fun σ => (Finset.mul_prod_erase _ _ (mem_univ i0)).symm
  have hQ : ∀ (σ : Fin N → Ω) (s : Ω), ∏ i ∈ univ.erase i0, ν (Function.update σ i0 s i) =
      ∏ i ∈ univ.erase i0, ν (σ i) := by
    intro σ s; apply prod_congr rfl; intro i hi
    rw [Function.update_of_ne (ne_of_mem_erase hi)]
  let e : Ω × (Fin N → Ω) ≃ Ω × (Fin N → Ω) :=
    { toFun := fun p => (p.2 i0, Function.update p.2 i0 p.1)
      invFun := fun p => (p.2 i0, Function.update p.2 i0 p.1)
      left_inv := by intro p; simp
      right_inv := by intro p; simp }
  have h1 : ∑ s, ν s * ∑ σ : Fin N → Ω, (∏ i, ν (σ i)) * Φ (Function.update σ i0 s) =
      ∑ p : Ω × (Fin N → Ω), ν p.1 * ((∏ i, ν (p.2 i)) * Φ (Function.update p.2 i0 p.1)) := by
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl; intro s _; rw [mul_sum]
  have h2 : ∑ p : Ω × (Fin N → Ω), ν p.1 * ((∏ i, ν (p.2 i)) * Φ (Function.update p.2 i0 p.1)) =
      ∑ p : Ω × (Fin N → Ω), ν p.1 * ((∏ i, ν (p.2 i)) * Φ p.2) := by
    apply Fintype.sum_equiv e
    intro p
    simp only [e, Equiv.coe_fn_mk]
    rw [hP p.2, hP (Function.update p.2 i0 p.1), hQ, Function.update_self]
    ring
  rw [h1, h2, Fintype.sum_prod_type]
  simp_rw [← mul_sum]
  rw [← sum_mul, hν1, one_mul]

lemma sumP (ν : Ω → ℝ) (hν1 : ∑ ω, ν ω = 1) :
    ∑ σ : Fin N → Ω, ∏ i, ν (σ i) = 1 := by
  rw [← Fintype.prod_sum (fun _ ω => ν ω)]
  simp [hν1]

lemma bound_trivial (ν : Ω → ℝ) (hν0 : ∀ ω, 0 ≤ ν ω) (hν1 : ∑ ω, ν ω = 1)
    (Φ : (Fin N → Ω) → ℝ) (K : ℝ) (hΦ : ∀ σ, Φ σ ≤ K) :
    ∑ σ : Fin N → Ω, (∏ i, ν (σ i)) * Φ σ ≤ K := by
  calc ∑ σ : Fin N → Ω, (∏ i, ν (σ i)) * Φ σ ≤ ∑ σ : Fin N → Ω, (∏ i, ν (σ i)) * K :=
        sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (hΦ σ)
          (prod_nonneg fun i _ => hν0 _)
    _ = K := by rw [← sum_mul, sumP ν hν1, one_mul]

lemma cut_closed (st : Ω → Finset (Fin m)) (i0 : Fin N) (s : Ω)
    (V : Finset (Fin N × Fin m → ZMod 2)) (hV : ∀ a ∈ V, ∀ b ∈ V, a + b ∈ V) :
    ∀ a ∈ cut st i0 s V, ∀ b ∈ cut st i0 s V, a + b ∈ cut st i0 s V := by
  intro a ha b hb
  simp only [cut, mem_filter] at *
  refine ⟨hV a ha.1 b hb.1, fun j hj => ?_⟩
  simp [ha.2 j hj, hb.2 j hj]

lemma kernel_half (V : Finset (Fin N × Fin m → ZMod 2)) (hV : ∀ a ∈ V, ∀ b ∈ V, a + b ∈ V)
    (k : Fin N × Fin m) (w0 : Fin N × Fin m → ZMod 2) (hw0 : w0 ∈ V) (hk : w0 k ≠ 0) :
    2 * (V.filter (fun w => w k = 0)).card ≤ V.card := by
  have hinj : (V.filter (fun w => w k = 0)).card ≤ (V.filter (fun w => ¬ w k = 0)).card := by
    apply card_le_card_of_injOn (fun w => w + w0)
    · intro w hw
      simp only [coe_filter, Set.mem_ofPred_eq] at hw ⊢
      refine ⟨hV w hw.1 w0 hw0, ?_⟩
      simp [hw.2, hk]
    · intro a _ b _ hab
      simpa using hab
  have := card_filter_add_card_filter_not (s := V) (fun w => w k = 0)
  omega

theorem gen (ν : Ω → ℝ) (hν0 : ∀ ω, 0 ≤ ν ω) (hν1 : ∑ ω, ν ω = 1)
    (st : Ω → Finset (Fin m)) (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hδ : ∀ j, δ ≤ ∑ ω, if j ∈ st ω then ν ω else 0) (B : Finset (Fin N)) :
    ∀ (V : Finset (Fin N × Fin m → ZMod 2)), (∀ a ∈ V, ∀ b ∈ V, a + b ∈ V) → ∀ R : ℕ,
      ∑ σ : Fin N → Ω, (∏ i, ν (σ i)) *
        (if R ≤ (T st B σ V).card then ((restr st B σ V).card : ℝ) else 0)
        ≤ (1 - δ / 2) ^ R * V.card := by
  have hq : 0 ≤ 1 - δ / 2 := by linarith
  have trivR0 : ∀ (B : Finset (Fin N)) (V : Finset (Fin N × Fin m → ZMod 2)),
      ∑ σ : Fin N → Ω, (∏ i, ν (σ i)) *
        (if 0 ≤ (T st B σ V).card then ((restr st B σ V).card : ℝ) else 0)
        ≤ (1 - δ / 2) ^ 0 * V.card := by
    intro B V
    rw [pow_zero, one_mul]
    apply bound_trivial ν hν0 hν1
    intro σ
    rw [if_pos (Nat.zero_le _)]
    exact_mod_cast card_le_card (filter_subset _ _)
  induction B using Finset.induction_on with
  | empty =>
    intro V _ R
    rcases R with _ | R
    · exact trivR0 ∅ V
    · have : ∀ σ : Fin N → Ω, (T st ∅ σ V).card = 0 := by intro σ; simp [T]
      simp only [this, Nat.le_zero, Nat.add_one_ne_zero, if_false, mul_zero, sum_const_zero]
      positivity
  | insert i0 B hi0 ih =>
    intro V hV R
    by_cases hA : ∀ w ∈ V, ∀ j, w (i0, j) = 0
    · have hcut : ∀ s, cut st i0 s V = V := by
        intro s; apply filter_true_of_mem; intro w hw j _; exact hA w hw j
      have hr : ∀ σ, restr st (insert i0 B) σ V = restr st B σ V := by
        intro σ; rw [restr_insert, hcut]
      have hT : ∀ σ, T st (insert i0 B) σ V = T st B σ V := by
        intro σ
        unfold T
        rw [hr σ, filter_insert, if_neg]
        rintro ⟨w, hw, j, hj⟩
        exact hj (hA w (filter_subset _ _ hw) j)
      simp_rw [hr, hT]
      exact ih V hV R
    · push Not at hA
      obtain ⟨w0, hw0, j0, hj0⟩ := hA
      rcases R with _ | R
      · exact trivR0 _ V
      · -- step 1
        let Ψ : (Fin N → Ω) → ℝ := fun σ =>
          if R ≤ (T st B σ (cut st i0 (σ i0) V)).card then
            ((restr st B σ (cut st i0 (σ i0) V)).card : ℝ) else 0
        have hstep : ∀ σ : Fin N → Ω,
            (if R + 1 ≤ (T st (insert i0 B) σ V).card then
              ((restr st (insert i0 B) σ V).card : ℝ) else 0) ≤ Ψ σ := by
          intro σ
          have hsub : T st (insert i0 B) σ V ⊆ insert i0 (T st B σ (cut st i0 (σ i0) V)) := by
            intro i hi
            simp only [T, mem_filter, mem_insert] at hi ⊢
            rcases hi with ⟨hi1 | hi1, hw⟩
            · left; exact hi1
            · right; refine ⟨hi1, ?_⟩
              rw [restr_insert] at hw; exact hw
          have hc := (card_le_card hsub).trans (card_insert_le _ _)
          simp only [Ψ]
          rw [restr_insert]
          split_ifs with h1 h2
          · exact le_rfl
          · omega
          · positivity
          · exact le_rfl
        have h2 : ∑ σ : Fin N → Ω, (∏ i, ν (σ i)) *
            (if R + 1 ≤ (T st (insert i0 B) σ V).card then
              ((restr st (insert i0 B) σ V).card : ℝ) else 0) ≤
            ∑ σ : Fin N → Ω, (∏ i, ν (σ i)) * Ψ σ :=
          sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (hstep σ)
            (prod_nonneg fun i _ => hν0 _)
        refine h2.trans ?_
        rw [split ν hν1 i0 Ψ]
        have hΨ : ∀ s σ, Ψ (Function.update σ i0 s) =
            if R ≤ (T st B σ (cut st i0 s V)).card then
              ((restr st B σ (cut st i0 s V)).card : ℝ) else 0 := by
          intro s σ
          simp only [Ψ, Function.update_self, T_update st i0 B hi0, restr_update st i0 B hi0]
        simp_rw [hΨ]
        have h3 : ∀ s, ν s * ∑ σ : Fin N → Ω, (∏ i, ν (σ i)) *
            (if R ≤ (T st B σ (cut st i0 s V)).card then
              ((restr st B σ (cut st i0 s V)).card : ℝ) else 0) ≤
            ν s * ((1 - δ / 2) ^ R * (cut st i0 s V).card) := fun s =>
          mul_le_mul_of_nonneg_left (ih (cut st i0 s V) (cut_closed st i0 s V hV) R) (hν0 s)
        refine (sum_le_sum fun s _ => h3 s).trans ?_
        -- halving
        have hK := kernel_half V hV (i0, j0) w0 hw0 hj0
        have hcs : ∀ s, ((cut st i0 s V).card : ℝ) ≤
            V.card * (1 - (if j0 ∈ st s then 1 / 2 else 0)) := by
          intro s
          split_ifs with hs
          · have : cut st i0 s V ⊆ V.filter (fun w => w (i0, j0) = 0) := by
              intro w hw
              simp only [cut, mem_filter] at hw ⊢
              exact ⟨hw.1, hw.2 j0 hs⟩
            have := card_le_card this
            have hK' : (2 : ℝ) * (V.filter (fun w => w (i0, j0) = 0)).card ≤ V.card := by
              exact_mod_cast hK
            have : ((cut st i0 s V).card : ℝ) ≤ (V.filter (fun w => w (i0, j0) = 0)).card := by
              exact_mod_cast this
            linarith
          · simp only [sub_zero, mul_one]
            exact_mod_cast card_le_card (filter_subset _ _)
        have hpow : 0 ≤ (1 - δ / 2) ^ R := pow_nonneg hq R
        calc ∑ s, ν s * ((1 - δ / 2) ^ R * (cut st i0 s V).card)
            ≤ ∑ s, ν s * ((1 - δ / 2) ^ R * (V.card * (1 - (if j0 ∈ st s then 1 / 2 else 0)))) :=
              sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (hcs s) hpow) (hν0 s)
          _ = (1 - δ / 2) ^ R * V.card *
                (∑ s, ν s - (∑ s, if j0 ∈ st s then ν s else 0) / 2) := by
              rw [sum_div, ← sum_sub_distrib, mul_sum]
              apply sum_congr rfl; intro s _
              split_ifs <;> ring
          _ ≤ (1 - δ / 2) ^ R * V.card * (1 - δ / 2) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              rw [hν1]; linarith [hδ j0]
          _ = (1 - δ / 2) ^ (R + 1) * V.card := by ring

end HLVHalving

theorem solution {Ω : Type*} [Fintype Ω] (N m : ℕ) (ν : Ω → ℝ)
    (hν0 : ∀ ω, 0 ≤ ν ω) (hν1 : ∑ ω, ν ω = 1) (st : Ω → Finset (Fin m)) (δ : ℝ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hδ : ∀ j, δ ≤ ∑ ω, if j ∈ st ω then ν ω else 0)
    (V : Finset (Fin N × Fin m → ZMod 2)) (h0 : (0 : Fin N × Fin m → ZMod 2) ∈ V)
    (hadd : ∀ a ∈ V, ∀ b ∈ V, a + b ∈ V) (R : ℕ) :
    ∑ σ : Fin N → Ω, (∏ i, ν (σ i)) *
      (if R ≤ (Finset.univ.filter (fun i => ∃ w ∈ V,
            (∀ i' j, j ∈ st (σ i') → w (i', j) = 0) ∧ ∃ j, w (i, j) ≠ 0)).card
        then ((V.filter (fun w => ∀ i' j, j ∈ st (σ i') → w (i', j) = 0)).card : ℝ)
        else 0) ≤ (1 - δ / 2) ^ R * V.card := by
  have hg := HLVHalving.gen ν hν0 hν1 st δ hδ0 hδ1 hδ Finset.univ V hadd R
  have h1 : ∀ σ : Fin N → Ω, (Finset.univ.filter (fun i => ∃ w ∈ V,
            (∀ i' j, j ∈ st (σ i') → w (i', j) = 0) ∧ ∃ j, w (i, j) ≠ 0)) =
      HLVHalving.T st Finset.univ σ V := by
    intro σ; ext i; simp [HLVHalving.T, HLVHalving.restr, and_assoc]
  have h2 : ∀ σ : Fin N → Ω, (V.filter (fun w => ∀ i' j, j ∈ st (σ i') → w (i', j) = 0)) =
      HLVHalving.restr st Finset.univ σ V := by
    intro σ; ext w; simp [HLVHalving.restr]
  simp_rw [h1, h2]
  exact hg
