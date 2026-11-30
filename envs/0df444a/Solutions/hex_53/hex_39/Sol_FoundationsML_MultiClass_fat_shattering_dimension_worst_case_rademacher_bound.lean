-- Prove2me | solution 1 for FoundationsML.MultiClass.fat_shattering_dimension_worst_case_rademacher_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:00:06.168834+00:00
-- url     : https://prove2.me/submissions/335781f3-10d1-4abf-a043-257fa4a45477

import Mathlib
import Theorems.hex_96.hex_c2.Thm_FoundationsML_MultiClass_rademacher_equal_coefficient_khintchine_lower_bound

open Finset

namespace FATAux

def sg (b : Bool) : ℝ := if b then 1 else -1

lemma marginal {ι β : Type} [Fintype ι] [DecidableEq ι] [Fintype β] (j : ι) (g : β → ℝ) :
    ∑ F : ι → β, g (F j) = (Fintype.card β : ℝ) ^ (Fintype.card ι - 1) * ∑ b, g b := by
  have h := Fintype.prod_sum (fun (k : ι) (b : β) => if k = j then g b else 1)
  have e1 : ∀ F : ι → β, ∏ k, (if k = j then g (F k) else 1) = g (F j) := by
    intro F; rw [prod_ite_eq' univ j]; simp
  simp only [e1] at h
  rw [← h, ← mul_prod_erase univ _ (mem_univ j)]
  simp only [if_true]
  rw [mul_comm]
  congr 1
  rw [prod_congr rfl (g := fun _ => ∑ _b : β, (1 : ℝ))
    fun k hk => by simp only [if_neg (ne_of_mem_erase hk)]]
  simp [card_erase_of_mem (mem_univ j)]

lemma sum_sg (n : ℕ) (a : Fin n) : ∑ σ : Fin n → Bool, sg (σ a) = 0 := by
  rw [marginal a sg]; simp [sg]

lemma restrict_sum {n : ℕ} (A : Finset (Fin n)) (g : (A → Bool) → ℝ) :
    ∑ σ : Fin n → Bool, g (fun a => σ a) = (2 : ℝ) ^ (n - A.card) * ∑ τ : A → Bool, g τ := by
  rw [← (Equiv.piEquivPiSubtypeProd (fun a => a ∈ A) (fun _ => Bool)).symm.sum_comp,
    Fintype.sum_prod_type]
  have e : ∀ (τ : {a // a ∈ A} → Bool) (ρ : {a // a ∉ A} → Bool),
      (fun a : A => (Equiv.piEquivPiSubtypeProd (fun a => a ∈ A) (fun _ => Bool)).symm (τ, ρ) a) = τ := by
    intro τ ρ; funext a; simp [Equiv.piEquivPiSubtypeProd, a.2]
  simp only [e, sum_const, card_univ, nsmul_eq_mul]
  rw [mul_sum]
  refine sum_congr rfl fun τ _ => ?_
  congr 1
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype_compl, Fintype.card_fin]
  simp

lemma fiber_khintchine {n : ℕ} (A : Finset (Fin n)) :
    Real.sqrt (A.card / 2) ≤ (1 / (2 : ℝ) ^ n) * ∑ σ : Fin n → Bool, |∑ a ∈ A, sg (σ a)| := by
  have h2 : ∀ σ : Fin n → Bool, |∑ a ∈ A, sg (σ a)| = |∑ a : A, sg ((fun a : A => σ a) a)| :=
    fun σ => by rw [sum_coe_sort A (fun a => sg (σ a))]
  simp_rw [h2]
  rw [restrict_sum A (fun τ => |∑ a : A, sg (τ a)|)]
  have h3 : ∑ τ : A → Bool, |∑ a : A, sg (τ a)| = ∑ δ : Fin A.card → Bool, |∑ k, sg (δ k)| := by
    let e : A ≃ Fin A.card := A.equivFin
    rw [← (e.arrowCongr (Equiv.refl Bool)).sum_comp]
    refine sum_congr rfl fun τ _ => ?_
    congr 1
    rw [← e.symm.sum_comp]
    rfl
  rw [h3]
  have hK := FoundationsML.MultiClass.rademacher_equal_coefficient_khintchine_lower_bound A.card
  have hk : A.card ≤ n := by simpa using card_le_univ A
  have hp : (2 : ℝ) ^ n = 2 ^ (n - A.card) * 2 ^ A.card := by
    rw [← pow_add, Nat.sub_add_cancel hk]
  rw [hp]
  have : (1 / ((2 : ℝ) ^ (n - A.card) * 2 ^ A.card)) * ((2 : ℝ) ^ (n - A.card) *
      ∑ δ : Fin A.card → Bool, |∑ k, sg (δ k)|) = (∑ δ : Fin A.card → Bool, |∑ k, sg (δ k)|) / 2 ^ A.card := by
    field_simp
  rw [this]
  exact hK

end FATAux

open FATAux

theorem solution {Z : Type} (F : Set (Z → ℝ)) (B : ℝ) (hB : ∀ f ∈ F, ∀ z, |f z| ≤ B)
    (n : ℕ) (hn : 1 ≤ n) (ε : ℝ) (hε : 0 < ε) :
    let Rn : ℝ := ⨆ z : Fin n → Z, (1 / (2 : ℝ) ^ n) * ∑ σ : Fin n → Bool,
        ⨆ f : F, (1 / (n : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * (f : Z → ℝ) (z i)
    2 * Rn < ε →
    ∀ (D : ℕ) (x : Fin D → Z) (s : Fin D → ℝ), 1 ≤ D →
      (∀ δ : Fin D → Bool, ∃ f ∈ F, ∀ i, (if δ i then (1 : ℝ) else -1) * (f (x i) - s i) ≥ ε / 2) →
      (D : ℝ) < 16 * n * Rn ^ 2 / ε ^ 2 := by
  intro Rn hR D x s hD hsh
  have hsg : ∀ b : Bool, (if b then (1 : ℝ) else -1) = sg b := fun _ => rfl
  simp only [hsg] at hsh
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hF : F.Nonempty := by obtain ⟨f, hf, -⟩ := hsh (fun _ => true); exact ⟨f, hf⟩
  haveI : Nonempty F := hF.to_subtype
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have hin : ∀ (z : Fin n → Z) (σ : Fin n → Bool) (f : F),
      (1 / (n : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * (f : Z → ℝ) (z i) ≤ B := by
    intro z σ f
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hnR]
    calc ∑ i, (if σ i then (1 : ℝ) else -1) * (f : Z → ℝ) (z i) ≤ ∑ _i : Fin n, B :=
          sum_le_sum fun i _ => by
            have := abs_le.1 (hB f.1 f.2 (z i))
            split_ifs <;> linarith
      _ = B * n := by simp [mul_comm]
  have hinb : ∀ (z : Fin n → Z) (σ : Fin n → Bool), BddAbove (Set.range fun f : F =>
      (1 / (n : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * (f : Z → ℝ) (z i)) :=
    fun z σ => ⟨B, Set.forall_mem_range.2 fun f => hin z σ f⟩
  have hcard : ((univ : Finset (Fin n → Bool)).card : ℝ) = 2 ^ n := by
    simp [Fintype.card_bool]
  have houtb : BddAbove (Set.range fun z : Fin n → Z => (1 / (2 : ℝ) ^ n) * ∑ σ : Fin n → Bool,
        ⨆ f : F, (1 / (n : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * (f : Z → ℝ) (z i)) := by
    refine ⟨B, Set.forall_mem_range.2 fun z => ?_⟩
    calc _ ≤ (1 / (2 : ℝ) ^ n) * ∑ _σ : Fin n → Bool, B :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun σ _ => ciSup_le fun f => hin z σ f) (by positivity)
      _ = B := by rw [sum_const, nsmul_eq_mul, hcard]; field_simp
  let T : (Fin n → Fin D) → Fin D → (Fin n → Bool) → ℝ :=
    fun V j σ => ∑ a ∈ univ.filter (fun a => V a = j), sg (σ a)
  have key : ∀ V : Fin n → Fin D,
      (ε / (2 * n)) * ((1 / (2 : ℝ) ^ n) * ∑ σ : Fin n → Bool, ∑ j, |T V j σ|) ≤ Rn := by
    intro V
    have hle : (1 / (2 : ℝ) ^ n) * ∑ σ : Fin n → Bool,
        (⨆ f : F, (1 / (n : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * (f : Z → ℝ) (x (V i))) ≤ Rn :=
      le_ciSup houtb (fun i => x (V i))
    refine le_trans ?_ hle
    have hpt : ∀ σ : Fin n → Bool, (ε / (2 * n)) * ∑ j, |T V j σ| +
        (1 / (n : ℝ)) * ∑ j, T V j σ * s j ≤
        ⨆ f : F, (1 / (n : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * (f : Z → ℝ) (x (V i)) := by
      intro σ
      obtain ⟨f, hf, hfs⟩ := hsh (fun j => decide (0 ≤ T V j σ))
      refine le_trans ?_ (le_ciSup (hinb (fun i => x (V i)) σ) ⟨f, hf⟩)
      simp only [hsg]
      have hfib : ∑ i, sg (σ i) * f (x (V i)) = ∑ j, T V j σ * f (x j) := by
        rw [← sum_fiberwise univ V (fun i => sg (σ i) * f (x (V i)))]
        refine sum_congr rfl fun j _ => ?_
        simp only [T, sum_mul]
        refine sum_congr rfl fun i hi => ?_
        rw [(mem_filter.1 hi).2]
      rw [hfib]
      have hj : ∀ j, (ε / 2) * |T V j σ| ≤ T V j σ * (f (x j) - s j) := by
        intro j
        have h := hfs j
        by_cases hT : 0 ≤ T V j σ
        · simp only [hT, decide_true, sg, if_true, one_mul] at h
          rw [abs_of_nonneg hT]; nlinarith
        · simp only [hT, decide_false, sg, Bool.false_eq_true, if_false] at h
          push_neg at hT
          rw [abs_of_neg hT]; nlinarith
      have : (ε / (2 * n)) * ∑ j, |T V j σ| + (1 / (n : ℝ)) * ∑ j, T V j σ * s j =
          (1 / (n : ℝ)) * (∑ j, (ε / 2) * |T V j σ| + ∑ j, T V j σ * s j) := by
        rw [← mul_sum]; field_simp
      rw [this]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have : ∑ j, T V j σ * f (x j) = ∑ j, (T V j σ * (f (x j) - s j) + T V j σ * s j) :=
        sum_congr rfl fun j _ => by ring
      rw [this, sum_add_distrib]
      linarith [sum_le_sum fun j (_ : j ∈ univ) => hj j]
    have hzero : ∑ σ : Fin n → Bool, (1 / (n : ℝ)) * ∑ j, T V j σ * s j = 0 := by
      rw [← mul_sum, sum_comm]
      have : ∀ j, ∑ σ : Fin n → Bool, T V j σ * s j = 0 := by
        intro j
        simp only [T, sum_mul]
        rw [sum_comm]
        exact sum_eq_zero fun a _ => by rw [← sum_mul, sum_sg n a, zero_mul]
      simp [this]
    calc (ε / (2 * n)) * ((1 / (2 : ℝ) ^ n) * ∑ σ : Fin n → Bool, ∑ j, |T V j σ|)
        = (1 / (2 : ℝ) ^ n) * ∑ σ : Fin n → Bool, ((ε / (2 * n)) * ∑ j, |T V j σ| +
            (1 / (n : ℝ)) * ∑ j, T V j σ * s j) := by
          rw [sum_add_distrib, hzero, add_zero, ← mul_sum]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (sum_le_sum fun σ _ => hpt σ) (by positivity)
  have habs : ∀ b, |sg b| = 1 := by intro b; cases b <;> simp [sg]
  rcases lt_or_ge n D with hlt | hle
  · -- too many shattered points: contradiction
    exfalso
    let V : Fin n → Fin D := Fin.castLE hlt.le
    have hV : Function.Injective V := Fin.castLE_injective _
    have hTa : ∀ σ a, T V (V a) σ = sg (σ a) := by
      intro σ a
      simp only [T]
      rw [show univ.filter (fun b => V b = V a) = {a} from by ext b; simp [hV.eq_iff]]
      simp
    have hsum : ∀ σ, (n : ℝ) ≤ ∑ j, |T V j σ| := by
      intro σ
      calc (n : ℝ) = ∑ a : Fin n, |T V (V a) σ| := by simp [hTa, habs]
        _ = ∑ j ∈ univ.image V, |T V j σ| := (sum_image (f := fun j => |T V j σ|) fun a _ b _ h => hV h).symm
        _ ≤ ∑ j, |T V j σ| :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => abs_nonneg _
    have h1 := key V
    have h2 : (n : ℝ) ≤ (1 / (2 : ℝ) ^ n) * ∑ σ : Fin n → Bool, ∑ j, |T V j σ| := by
      calc (n : ℝ) = (1 / (2 : ℝ) ^ n) * ∑ _σ : Fin n → Bool, (n : ℝ) := by
            rw [sum_const, nsmul_eq_mul, hcard]; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (sum_le_sum fun σ _ => hsum σ) (by positivity)
    have h3 : ε / 2 ≤ Rn := by
      calc ε / 2 = (ε / (2 * n)) * n := by field_simp
        _ ≤ _ := le_trans (mul_le_mul_of_nonneg_left h2 (by positivity)) h1
    linarith
  · -- D ≤ n: balanced assignment
    have hD0 : 0 < D := hD
    let V : Fin n → Fin D := fun a => ⟨(a : ℕ) % D, Nat.mod_lt _ hD0⟩
    set K : ℕ := (n - 1) / D + 1 with hKdef
    have hK1 : 1 ≤ K := Nat.le_add_left 1 _
    have hfibK : ∀ j, (univ.filter (fun a => V a = j)).card ≤ K := by
      intro j
      calc _ ≤ (range K).card := by
            apply card_le_card_of_injOn (fun a : Fin n => (a : ℕ) / D)
            · intro a _
              simp only [coe_range, Set.mem_Iio]
              have ha := a.2
              have : (a : ℕ) / D ≤ (n - 1) / D := Nat.div_le_div_right (by omega)
              omega
            · intro a ha b hb hab
              simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at ha hb
              have h1 : (a : ℕ) % D = (b : ℕ) % D := by
                have := congrArg Fin.val (ha.trans hb.symm); simpa [V] using this
              apply Fin.ext
              simp only at hab
              rw [← Nat.div_add_mod (a : ℕ) D, ← Nat.div_add_mod (b : ℕ) D, h1, hab]
        _ = K := card_range K
    have hsumk : ∑ j, ((univ.filter (fun a => V a = j)).card : ℝ) = n := by
      have := card_eq_sum_card_fiberwise (s := (univ : Finset (Fin n))) (t := (univ : Finset (Fin D)))
        (f := V) (fun _ _ => mem_univ _)
      rw [card_univ, Fintype.card_fin] at this
      exact_mod_cast this.symm
    have hKR : (0 : ℝ) < K := by exact_mod_cast hK1
    set q := Real.sqrt (2 * K) with hq
    have hq0 : 0 < q := Real.sqrt_pos.2 (by positivity)
    have hqsq : q ^ 2 = 2 * K := Real.sq_sqrt (by positivity)
    have hfj : ∀ j, ((univ.filter (fun a => V a = j)).card : ℝ) / q ≤
        (1 / (2 : ℝ) ^ n) * ∑ σ : Fin n → Bool, |T V j σ| := by
      intro j
      refine le_trans ?_ (fiber_khintchine (univ.filter (fun a => V a = j)))
      set k : ℝ := ((univ.filter (fun a => V a = j)).card : ℝ)
      have hk0 : 0 ≤ k := Nat.cast_nonneg _
      have hkK : k ≤ K := by simp only [k]; exact_mod_cast hfibK j
      apply Real.le_sqrt_of_sq_le
      rw [div_pow, hqsq, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have hlow : (n : ℝ) / q ≤ (1 / (2 : ℝ) ^ n) * ∑ σ : Fin n → Bool, ∑ j, |T V j σ| := by
      rw [sum_comm, mul_sum, ← hsumk, sum_div]
      exact sum_le_sum fun j _ => hfj j
    have hRq : ε / (2 * q) ≤ Rn := by
      calc ε / (2 * q) = (ε / (2 * n)) * (n / q) := by field_simp
        _ ≤ _ := le_trans (mul_le_mul_of_nonneg_left hlow (by positivity)) (key V)
    have hRpos : 0 < Rn := lt_of_lt_of_le (by positivity) hRq
    have hε2 : ε ≤ 2 * q * Rn := by
      rw [div_le_iff₀ (by positivity)] at hRq; linarith
    have hsq : ε ^ 2 ≤ 8 * K * Rn ^ 2 := by
      have := pow_le_pow_left₀ hε.le hε2 2
      nlinarith [hqsq]
    have hDK : (D : ℝ) * K < 2 * n := by
      have hm : D * ((n - 1) / D) ≤ n - 1 := Nat.mul_div_le (n - 1) D
      have : D * K < 2 * n := by
        rw [hKdef, mul_add, mul_one]
        generalize D * ((n - 1) / D) = u at *
        omega
      exact_mod_cast this
    rw [lt_div_iff₀ (by positivity)]
    have hDpos : (0 : ℝ) ≤ D := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left hsq hDpos, mul_lt_mul_of_pos_right hDK (by positivity : 0 < 8 * Rn ^ 2)]
