-- Prove2me | solution 1 for ThermalMPSChain.theorem_8_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T23:22:54.90201+00:00
-- url     : https://prove2.me/submissions/7d8bb7e7-1620-48b2-9acf-a8aa864d55c1

import Mathlib
import Definitions.hex_7d.hex_96.Def_ThermalMPSChain_Chain
import Definitions.hex_7c.hex_34.Def_ThermalMPSChain_Stabilizer
import Definitions.hex_28.hex_b3.Def_ThermalMPSChain_Hamiltonian
import Definitions.hex_3a.hex_a7.Def_ThermalMPSChain_GrowthSets
import Definitions.hex_af.hex_f5.Def_ThermalMPSChain_Araki
import Theorems.hex_55.hex_5c.Thm_ThermalMPSChain_theorem_7_3
import Theorems.hex_84.hex_cc.Thm_ThermalMPSChain_lemma_8_3
import Theorems.hex_ef.hex_99.Thm_ThermalMPSChain_lemma_8_4
set_option autoImplicit false

open scoped BigOperators Matrix Nat

open ThermalMPSChain
open Classical

namespace L82Aux

variable {n : ℕ}

open scoped Matrix.Norms.Operator in
lemma exp_prod_series (H H' : Op n) (β : ℝ) :
    HasSum (fun t : ℕ => ∑ k ∈ Finset.range (t + 1),
        ((k ! : ℂ)⁻¹ • ((-(β : ℂ)) • H) ^ k) * (((t - k) ! : ℂ)⁻¹ • ((β : ℂ) • H') ^ (t - k)))
      (NormedSpace.exp ((-(β : ℂ)) • H) * NormedSpace.exp ((β : ℂ) • H')) := by
  have h1 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) ((-(β : ℂ)) • H)
  have h2 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) ((β : ℂ) • H')
  have hs1 := NormedSpace.norm_expSeries_summable' (𝕂 := ℂ) ((-(β : ℂ)) • H)
  have hs2 := NormedSpace.norm_expSeries_summable' (𝕂 := ℂ) ((β : ℂ) • H')
  have := hasSum_sum_range_mul_of_summable_norm hs1 hs2
  rw [h1.tsum_eq, h2.tsum_eq] at this
  exact this

lemma exp_prod_series' (H H' : Op n) (β : ℝ) :
    HasSum (fun t : ℕ => ∑ k ∈ Finset.range (t + 1),
        ((k ! : ℂ)⁻¹ • ((-(β : ℂ)) • H) ^ k) * (((t - k) ! : ℂ)⁻¹ • ((β : ℂ) • H') ^ (t - k)))
      (NormedSpace.exp ((-(β : ℂ)) • H) * NormedSpace.exp ((β : ℂ) • H')) :=
  exp_prod_series H H' β

lemma scal_eq (β : ℝ) (t k : ℕ) (hkt : k ≤ t) :
    (k ! : ℂ)⁻¹ * (-(β : ℂ)) ^ k * (((t - k) ! : ℂ)⁻¹ * (β : ℂ) ^ (t - k)) =
      (((β ^ t / (t ! : ℝ)) : ℝ) : ℂ) * (((t.choose k : ℕ) : ℂ) * (-1 : ℂ) ^ k) := by
  rw [Nat.cast_choose ℂ hkt]
  have h1 : (k ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have h2 : ((t - k) ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (t - k)
  have h3 : (t ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero t
  have hpow : (β : ℂ) ^ t = (β : ℂ) ^ k * (β : ℂ) ^ (t - k) := by
    rw [← pow_add, Nat.add_sub_cancel' hkt]
  push_cast
  rw [hpow, neg_pow]
  field_simp

lemma term_eq (H H' : Op n) (β : ℝ) (t : ℕ) :
    ∑ k ∈ Finset.range (t + 1),
        ((k ! : ℂ)⁻¹ • ((-(β : ℂ)) • H) ^ k) * (((t - k) ! : ℂ)⁻¹ • ((β : ℂ) • H') ^ (t - k)) =
      (((β ^ t / (t ! : ℝ)) : ℝ) : ℂ) • ∑ k ∈ Finset.range (t + 1),
        ((t.choose k : ℕ) : ℂ) • ((-H) ^ k * H' ^ (t - k)) := by
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hkt : k ≤ t := by simp at hk; omega
  have hneg : (-H) = (-1 : ℂ) • H := by simp
  rw [hneg, smul_pow, smul_pow, smul_pow, smul_smul, smul_smul, smul_mul_smul_comm,
    smul_mul_assoc, smul_smul, smul_smul]
  congr 1
  rw [scal_eq β t k hkt]
  ring

lemma binom (H H' : Op n) (t : ℕ) (Y : Op n) :
    (-1 : ℂ) ^ t • (fun Z => H * Z - Z * H')^[t] Y =
      ∑ k ∈ Finset.range (t + 1), ((t.choose k : ℕ) : ℂ) • ((-H) ^ k * Y * H' ^ (t - k)) := by
  set x : Module.End ℂ (Op n) := LinearMap.mulLeft ℂ (-H) with hx
  set y : Module.End ℂ (Op n) := LinearMap.mulRight ℂ H' with hy
  have hcomm : Commute x y := LinearMap.commute_mulLeft_right (-H) H'
  have hxy : ∀ Z, (x + y) Z = -(H * Z - Z * H') := by
    intro Z
    simp [hx, hy]
    abel
  have hit : ∀ m : ℕ, ((x + y) ^ m) Y = (-1 : ℂ) ^ m • (fun Z => H * Z - Z * H')^[m] Y := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', Module.End.mul_apply, ih, map_smul, hxy, Function.iterate_succ_apply',
        pow_succ, mul_comm, ← smul_smul, neg_one_smul]
      exact smul_neg _ _
  rw [← hit, hcomm.add_pow, LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [Module.End.mul_apply, Module.End.mul_apply]
  rw [show ((t.choose k : ℕ) : Module.End ℂ (Op n)) = ((t.choose k : ℕ) : ℂ) • (1 : Module.End ℂ (Op n)) by
    rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul, mul_one]]
  simp only [LinearMap.smul_apply, Module.End.one_apply, map_smul, hx, hy,
    LinearMap.pow_mulLeft, LinearMap.pow_mulRight, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
  rw [mul_assoc]

end L82Aux

namespace L82Aux

variable {n : ℕ}

lemma supp_mono {X : Op n} {S T : Set (Fin n)} (hX : IsSupportedOn X S) (hST : S ⊆ T) :
    IsSupportedOn X T := by
  obtain ⟨OS, hOS⟩ := hX
  refine ⟨fun u v => if (∀ i : T, i.1 ∉ S → u i = v i) then
    OS (fun i : S => u ⟨i.1, hST i.2⟩) (fun i : S => v ⟨i.1, hST i.2⟩) else 0, fun x y => ?_⟩
  rw [hOS]
  by_cases h1 : ∀ i, i ∉ S → x i = y i
  · have h2 : ∀ i, i ∉ T → x i = y i := fun i hi => h1 i (fun hs => hi (hST hs))
    have h3 : ∀ i : T, i.1 ∉ S → x i = y i := fun i hi => h1 i hi
    rw [if_pos h1, if_pos h2]
    beta_reduce
    rw [if_pos h3]
  · rw [if_neg h1]
    by_cases h2 : ∀ i, i ∉ T → x i = y i
    · rw [if_pos h2]
      have h3 : ¬ ∀ i : T, i.1 ∉ S → x i = y i := by
        intro h
        apply h1
        intro i hi
        by_cases hiT : i ∈ T
        · exact h ⟨i, hiT⟩ hi
        · exact h2 i hiT
      beta_reduce
      rw [if_neg h3]
    · rw [if_neg h2]

lemma supp_add {X Y : Op n} {S : Set (Fin n)} (hX : IsSupportedOn X S) (hY : IsSupportedOn Y S) :
    IsSupportedOn (X + Y) S := by
  obtain ⟨OX, hOX⟩ := hX
  obtain ⟨OY, hOY⟩ := hY
  refine ⟨OX + OY, fun x y => ?_⟩
  rw [Matrix.add_apply, hOX, hOY]
  split_ifs <;> simp

lemma supp_smul {X : Op n} {S : Set (Fin n)} (c : ℂ) (hX : IsSupportedOn X S) :
    IsSupportedOn (c • X) S := by
  obtain ⟨OX, hOX⟩ := hX
  refine ⟨c • OX, fun x y => ?_⟩
  rw [Matrix.smul_apply, hOX]
  split_ifs <;> simp

lemma supp_sub {X Y : Op n} {S : Set (Fin n)} (hX : IsSupportedOn X S) (hY : IsSupportedOn Y S) :
    IsSupportedOn (X - Y) S := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ Y]
  exact supp_add hX (supp_smul _ hY)

lemma supp_zero (S : Set (Fin n)) : IsSupportedOn (0 : Op n) S :=
  ⟨0, fun x y => by split_ifs <;> simp⟩

lemma supp_sum {ι : Type} (t : Finset ι) (X : ι → Op n) {S : Set (Fin n)}
    (h : ∀ i ∈ t, IsSupportedOn (X i) S) : IsSupportedOn (∑ i ∈ t, X i) S := by
  induction t using Finset.induction_on with
  | empty => simpa using supp_zero S
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact supp_add (h a (Finset.mem_insert_self _ _)) (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

lemma supp_mul {X Y : Op n} {S : Set (Fin n)} (hX : IsSupportedOn X S) (hY : IsSupportedOn Y S) :
    IsSupportedOn (X * Y) S := by
  obtain ⟨OX, hOX⟩ := hX
  obtain ⟨OY, hOY⟩ := hY
  refine ⟨OX * OY, fun x y => ?_⟩
  set e := Equiv.piEquivPiSubtypeProd (fun i : Fin n => i ∈ S) (fun _ => Fin 2) with he
  rw [Matrix.mul_apply]
  rw [Fintype.sum_equiv e (fun z => X x z * Y z y) (fun q => X x (e.symm q) * Y (e.symm q) y)
    (fun z => by simp)]
  rw [Fintype.sum_prod_type]
  have hres : ∀ (zS : {i // i ∈ S} → Fin 2) (zSc : {i // ¬ i ∈ S} → Fin 2),
      (fun i : ↥S => (e.symm (zS, zSc)) i.1) = zS := by
    intro zS zSc; funext i
    simp [he, Equiv.piEquivPiSubtypeProd_symm_apply, i.2]
  have hoff : ∀ (zS : {i // i ∈ S} → Fin 2) (zSc : {i // ¬ i ∈ S} → Fin 2) (i : Fin n) (hi : i ∉ S),
      (e.symm (zS, zSc)) i = zSc ⟨i, hi⟩ := by
    intro zS zSc i hi
    simp [he, Equiv.piEquivPiSubtypeProd_symm_apply, hi]
  have hinner : ∀ zS : {i // i ∈ S} → Fin 2,
      ∑ zSc : {i // ¬ i ∈ S} → Fin 2, X x (e.symm (zS, zSc)) * Y (e.symm (zS, zSc)) y =
        if (∀ i, i ∉ S → x i = y i) then OX (fun i : ↥S => x i) zS * OY zS (fun i : ↥S => y i)
        else 0 := by
    intro zS
    rw [Finset.sum_eq_single (fun i : {i // ¬ i ∈ S} => x i.1)]
    · rw [hOX, hOY, hres]
      have c1 : ∀ i, i ∉ S → x i = (e.symm (zS, fun i : {i // ¬ i ∈ S} => x i.1)) i := by
        intro i hi; rw [hoff _ _ i hi]
      rw [if_pos c1]
      by_cases hxy : ∀ i, i ∉ S → x i = y i
      · have c2 : ∀ i, i ∉ S → (e.symm (zS, fun i : {i // ¬ i ∈ S} => x i.1)) i = y i := by
          intro i hi; rw [hoff _ _ i hi]; exact hxy i hi
        rw [if_pos c2, if_pos hxy]
      · have c2 : ¬ ∀ i, i ∉ S → (e.symm (zS, fun i : {i // ¬ i ∈ S} => x i.1)) i = y i := by
          intro h; apply hxy; intro i hi; have := h i hi; rwa [hoff _ _ i hi] at this
        rw [if_neg c2, if_neg hxy, mul_zero]
    · intro zSc _ hne
      rw [hOX]
      have c1 : ¬ ∀ i, i ∉ S → x i = (e.symm (zS, zSc)) i := by
        intro h; apply hne; funext i
        have := h i.1 i.2
        rw [hoff _ _ i.1 i.2] at this
        exact this.symm
      rw [if_neg c1, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp only [hinner]
  by_cases hxy : ∀ i, i ∉ S → x i = y i
  · simp only [if_pos hxy, Matrix.mul_apply]
  · simp only [if_neg hxy, Finset.sum_const_zero]

lemma supp_comm {X Y : Op n} {S T : Set (Fin n)} (hX : IsSupportedOn X S) (hY : IsSupportedOn Y T)
    (hST : Disjoint S T) : X * Y = Y * X := by
  obtain ⟨OX, hOX⟩ := hX
  obtain ⟨OY, hOY⟩ := hY
  have hdis : ∀ i, i ∈ S → i ∉ T := fun i hS hT => Set.disjoint_left.mp hST hS hT
  ext x y
  rw [Matrix.mul_apply, Matrix.mul_apply]
  set z1 : Config n := fun i => if i ∈ S then y i else x i with hz1
  set z2 : Config n := fun i => if i ∈ T then y i else x i with hz2
  have hL : ∑ z, X x z * Y z y = X x z1 * Y z1 y := by
    apply Finset.sum_eq_single z1
    · intro z _ hz
      rw [hOX, hOY]
      by_cases c1 : ∀ i, i ∉ S → x i = z i
      · by_cases c2 : ∀ i, i ∉ T → z i = y i
        · exfalso; apply hz; funext i
          by_cases hi : i ∈ S
          · simp only [hz1, if_pos hi]; exact c2 i (hdis i hi)
          · simp only [hz1, if_neg hi]; exact (c1 i hi).symm
        · rw [if_neg c2, mul_zero]
      · rw [if_neg c1, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hR : ∑ z, Y x z * X z y = Y x z2 * X z2 y := by
    apply Finset.sum_eq_single z2
    · intro z _ hz
      rw [hOY, hOX]
      by_cases c1 : ∀ i, i ∉ T → x i = z i
      · by_cases c2 : ∀ i, i ∉ S → z i = y i
        · exfalso; apply hz; funext i
          by_cases hi : i ∈ T
          · simp only [hz2, if_pos hi]; exact c2 i (fun hs => hdis i hs hi)
          · simp only [hz2, if_neg hi]; exact (c1 i hi).symm
        · rw [if_neg c2, mul_zero]
      · rw [if_neg c1, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hL, hR, hOX, hOX, hOY, hOY]
  have a1 : ∀ i, i ∉ S → x i = z1 i := by intro i hi; simp [hz1, hi]
  have a2 : ∀ i, i ∉ T → x i = z2 i := by intro i hi; simp [hz2, hi]
  rw [if_pos a1, if_pos a2]
  have r1 : (fun i : ↥S => z1 i.1) = (fun i : ↥S => y i.1) := by
    funext i; simp [hz1, i.2]
  have r2 : (fun i : ↥T => z1 i.1) = (fun i : ↥T => x i.1) := by
    funext i
    have hnS : i.1 ∉ S := fun h => hdis i.1 h i.2
    simp [hz1, hnS]
  have r3 : (fun i : ↥T => z2 i.1) = (fun i : ↥T => y i.1) := by
    funext i; simp [hz2, i.2]
  have r4 : (fun i : ↥S => z2 i.1) = (fun i : ↥S => x i.1) := by
    funext i; simp [hz2, hdis i.1 i.2]
  rw [r1, r2, r3, r4]
  by_cases hc : ∀ i, i ∉ S → i ∉ T → x i = y i
  · have c1 : ∀ i, i ∉ T → z1 i = y i := by
      intro i hi
      by_cases his : i ∈ S
      · simp [hz1, his]
      · simp [hz1, his]; exact hc i his hi
    have c2 : ∀ i, i ∉ S → z2 i = y i := by
      intro i hi
      by_cases hit : i ∈ T
      · simp [hz2, hit]
      · simp [hz2, hit]; exact hc i hi hit
    rw [if_pos c1, if_pos c2]
    ring
  · have c1 : ¬ ∀ i, i ∉ T → z1 i = y i := by
      intro h; apply hc; intro i his hit
      have := h i hit; simpa [hz1, his] using this
    have c2 : ¬ ∀ i, i ∉ S → z2 i = y i := by
      intro h; apply hc; intro i his hit
      have := h i his; simpa [hz2, hit] using this
    rw [if_neg c1, if_neg c2, mul_zero, mul_zero]

lemma opNorm_mul_le (X Y : Op n) : opNorm (X * Y) ≤ opNorm X * opNorm Y := by
  unfold opNorm; rw [map_mul]; exact norm_mul_le _ _

lemma opNorm_sub_le (X Y : Op n) : opNorm (X - Y) ≤ opNorm X + opNorm Y := by
  unfold opNorm; rw [map_sub]; exact norm_sub_le _ _

lemma opNorm_nonneg (X : Op n) : 0 ≤ opNorm X := by unfold opNorm; exact norm_nonneg _

lemma opNorm_sum_le {ι : Type} (t : Finset ι) (X : ι → Op n) :
    opNorm (∑ i ∈ t, X i) ≤ ∑ i ∈ t, opNorm (X i) := by
  unfold opNorm; rw [map_sum]; exact norm_sum_le _ _

lemma comm_bound (A B : Op n) (hA : opNorm A ≤ 1) :
    opNorm (A * B - B * A) ≤ 2 * opNorm B := by
  have h1 := opNorm_sub_le (A * B) (B * A)
  have h2 := opNorm_mul_le A B
  have h3 := opNorm_mul_le B A
  have hB := opNorm_nonneg B
  have h4 : opNorm A * opNorm B ≤ opNorm B := by nlinarith [opNorm_nonneg A]
  have h5 : opNorm B * opNorm A ≤ opNorm B := by nlinarith [opNorm_nonneg A]
  linarith




section araki

variable {K : ℕ}

lemma W_eq (H : KLocalLine n K) (Y : Op n) :
    ∑ j ∈ Finset.Icc 1 (n + 1 - K), H.arakiStep j Y = H.ham * Y - Y * H.hamRest := by
  have hK : 2 ≤ K := H.two_le
  have hfirst : (Finset.Icc 1 (n + 1 - K)).filter (fun j => 1 ∈ Finset.Icc j (j + K - 1)) =
      (Finset.Icc 1 (n + 1 - K)).filter (fun j => j = 1) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
  have hstep : ∀ j, H.arakiStep j Y =
      (H.term j * Y - Y * H.term j) + (if j = 1 then Y * H.term j else 0) := by
    intro j
    unfold KLocalLine.arakiStep
    by_cases h : j = 1
    · subst h; simp
    · simp [h]
  simp only [hstep]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    ← Finset.sum_filter]
  unfold KLocalLine.hamRest KLocalLine.hamFirst KLocalLine.ham
  rw [hfirst, mul_sub, Finset.mul_sum (s := (Finset.Icc 1 (n + 1 - K)).filter (fun j => j = 1))]
  abel

lemma supp_one (S : Set (Fin n)) : IsSupportedOn (1 : Op n) S := by
  refine ⟨1, fun x y => ?_⟩
  simp only [Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · by_cases hoff : ∀ i, i ∉ S → x i = y i
    · rw [if_pos hoff, if_neg hxy]
      have : (fun i : ↥S => x i) ≠ (fun i : ↥S => y i) := by
        intro h
        apply hxy
        funext i
        by_cases hi : i ∈ S
        · exact congrFun h ⟨i, hi⟩
        · exact hoff i hi
      rw [if_neg this]
    · rw [if_neg hoff, if_neg hxy]

lemma opNorm_one : opNorm (1 : Op n) ≤ 1 := by
  unfold opNorm
  rw [map_one]
  exact ContinuousLinearMap.norm_id_le

lemma foldl_bound (H : KLocalLine n K) (ℓ : ℕ) :
    ∀ (l : List ℕ) (Y : Op n) (c : ℝ),
      (∀ j ∈ l, j ∈ Finset.Icc 1 (n + 1 - K) ∧ j + K - 1 ≤ ℓ) →
      IsSupportedOn Y (prefixSet n ℓ) → opNorm Y ≤ c →
      IsSupportedOn (l.foldl (fun Z j => H.arakiStep j Z) Y) (prefixSet n ℓ) ∧
        opNorm (l.foldl (fun Z j => H.arakiStep j Z) Y) ≤ 2 ^ l.length * c := by
  intro l
  induction l with
  | nil => intro Y c _ hY hc; simpa using ⟨hY, hc⟩
  | cons j l ih =>
    intro Y c hl hY hc
    have hj := hl j (List.mem_cons_self)
    have hHs : IsSupportedOn (H.term j) (prefixSet n ℓ) := by
      apply supp_mono (H.supported j hj.1)
      intro i hi
      simp only [siteSet, prefixSet, Set.mem_setOf_eq] at hi ⊢
      have := Finset.mem_Icc.mp hj.1
      omega
    have hc0 : 0 ≤ c := le_trans (opNorm_nonneg Y) hc
    have hs1 : IsSupportedOn (H.arakiStep j Y) (prefixSet n ℓ) := by
      unfold KLocalLine.arakiStep
      split_ifs with h
      · subst h; exact supp_mul hHs hY
      · exact supp_sub (supp_mul hHs hY) (supp_mul hY hHs)
    have hs2 : opNorm (H.arakiStep j Y) ≤ 2 * c := by
      unfold KLocalLine.arakiStep
      have hn := H.norm_le j hj.1
      split_ifs with h
      · subst h
        have := opNorm_mul_le (H.term 1) Y
        have : opNorm (H.term 1) * opNorm Y ≤ c := by
          calc opNorm (H.term 1) * opNorm Y ≤ 1 * c :=
                mul_le_mul hn hc (opNorm_nonneg _) zero_le_one
            _ = c := one_mul c
        linarith
      · have := comm_bound (H.term j) Y hn
        linarith
    have := ih (H.arakiStep j Y) (2 * c) (fun j' hj' => hl j' (List.mem_cons_of_mem _ hj')) hs1 hs2
    rw [List.foldl_cons, List.length_cons, pow_succ]
    refine ⟨this.1, ?_⟩
    calc opNorm (l.foldl (fun Z j => H.arakiStep j Z) (H.arakiStep j Y)) ≤ 2 ^ l.length * (2 * c) :=
          this.2
      _ = 2 ^ l.length * 2 * c := by ring

end araki


section growth

lemma Icc_union (l j K : ℕ) (hj1 : 1 ≤ j) (hjl : j ≤ l) :
    Finset.Icc 1 l ∪ Finset.Icc j (j + K - 1) = Finset.Icc 1 (max l (j + K - 1)) := by
  ext m
  simp only [Finset.mem_union, Finset.mem_Icc]
  omega

lemma union_snoc (K s N' : ℕ) (e : Fin s → Fin N') (x : Fin N') :
    growthUnion K (fun r : Fin (s + 1) => ((Fin.snoc e x : Fin (s + 1) → Fin N') r).val + 1) =
      growthUnion K (fun r => (e r).val + 1) ∪ edgeSites K (x.val + 1) := by
  ext m
  simp only [growthUnion, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
  rw [Fin.exists_fin_succ']
  simp [Fin.snoc_castSucc, Fin.snoc_last]


lemma valid_snoc (K s N' : ℕ) (hs : 1 ≤ s) (hK : 1 ≤ K) (e : Fin s → Fin N') (x : Fin N') (l : ℕ)
    (he : IsValidGrowth K (fun r => (e r).val + 1))
    (hu : growthUnion K (fun r => (e r).val + 1) = Finset.Icc 1 l) (hx1 : x.val + 1 ≤ l) :
    IsValidGrowth K (fun r : Fin (s + 1) => ((Fin.snoc e x : Fin (s + 1) → Fin N') r).val + 1) := by
  obtain ⟨_, h0, hstep⟩ := he
  refine ⟨Nat.succ_pos s, ?_, ?_⟩
  · intro r hr
    have hr' : r = Fin.castSucc ⟨0, hs⟩ := Fin.ext (by simp [hr])
    subst hr'
    simp only [Fin.snoc_castSucc]
    exact h0 ⟨0, hs⟩ rfl
  · intro r hr
    induction r using Fin.lastCases with
    | last =>
      simp only [Fin.snoc_last]
      refine ⟨x.val + 1, ?_⟩
      rw [Finset.mem_inter]
      constructor
      · simp only [edgeSites, Finset.mem_Icc]; omega
      · have hmem : x.val + 1 ∈ growthUnion K (fun r => (e r).val + 1) := by
          rw [hu]; simp only [Finset.mem_Icc]; omega
        simp only [growthUnion, Finset.mem_biUnion, Finset.mem_univ, true_and] at hmem
        obtain ⟨r', hr'⟩ := hmem
        rw [Finset.mem_biUnion]
        refine ⟨Fin.castSucc r', ?_, ?_⟩
        · simp [Fin.castSucc_lt_last]
        · simpa [Fin.snoc_castSucc] using hr'
    | cast r' =>
      simp only [Fin.snoc_castSucc]
      have hr' : 0 < r'.val := by simpa using hr
      obtain ⟨m, hm⟩ := hstep r' hr'
      refine ⟨m, ?_⟩
      rw [Finset.mem_inter] at hm ⊢
      refine ⟨hm.1, ?_⟩
      rw [Finset.mem_biUnion] at hm ⊢
      obtain ⟨r'', hr'', hm2⟩ := hm.2
      refine ⟨Fin.castSucc r'', ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr'' ⊢
        exact Fin.castSucc_lt_castSucc_iff.mpr hr''
      · simpa [Fin.snoc_castSucc] using hm2



lemma valid_init (K s N' : ℕ) (hs : 1 ≤ s) (e : Fin s → Fin N') (x : Fin N')
    (h : IsValidGrowth K (fun r : Fin (s + 1) => ((Fin.snoc e x : Fin (s + 1) → Fin N') r).val + 1)) :
    IsValidGrowth K (fun r => (e r).val + 1) ∧
      (edgeSites K (x.val + 1) ∩ growthUnion K (fun r => (e r).val + 1)).Nonempty := by
  obtain ⟨_, h0, hstep⟩ := h
  refine ⟨⟨hs, ?_, ?_⟩, ?_⟩
  · intro r hr
    have := h0 (Fin.castSucc r) (by simpa using hr)
    simpa [Fin.snoc_castSucc] using this
  · intro r hr
    have := hstep (Fin.castSucc r) (by simpa using hr)
    simp only [Fin.snoc_castSucc] at this
    obtain ⟨m, hm⟩ := this
    refine ⟨m, ?_⟩
    rw [Finset.mem_inter] at hm ⊢
    refine ⟨hm.1, ?_⟩
    rw [Finset.mem_biUnion] at hm ⊢
    obtain ⟨q1, hq1, hm2⟩ := hm.2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq1
    have hq2 : q1.val < s := by
      have := Fin.lt_def.mp hq1
      simp at this
      omega
    refine ⟨⟨q1.val, hq2⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [Fin.lt_def] at hq1 ⊢
      simpa using hq1
    · have hc : q1 = Fin.castSucc ⟨q1.val, hq2⟩ := Fin.ext rfl
      rw [hc, Fin.snoc_castSucc] at hm2
      exact hm2
  · have := hstep (Fin.last s) (by simp; omega)
    simp only [Fin.snoc_last] at this
    obtain ⟨m, hm⟩ := this
    refine ⟨m, ?_⟩
    rw [Finset.mem_inter] at hm ⊢
    refine ⟨hm.1, ?_⟩
    rw [Finset.mem_biUnion] at hm
    obtain ⟨q1, hq1, hm2⟩ := hm.2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq1
    have hq2 : q1.val < s := by
      have := Fin.lt_def.mp hq1
      simpa using this
    simp only [growthUnion, Finset.mem_biUnion, Finset.mem_univ, true_and]
    refine ⟨⟨q1.val, hq2⟩, ?_⟩
    have hc : q1 = Fin.castSucc ⟨q1.val, hq2⟩ := Fin.ext rfl
    rw [hc, Fin.snoc_castSucc] at hm2
    exact hm2

end growth


section growth2

variable {K : ℕ}

lemma valid_interval (hK : 2 ≤ K) : ∀ (t : ℕ) (e : Fin t → Fin (n + 1 - K)),
    IsValidGrowth K (fun r => (e r).val + 1) →
      ∃ m, growthUnion K (fun r => (e r).val + 1) = Finset.Icc 1 m ∧ m ≤ n ∧ 1 ≤ m := by
  intro t
  induction t with
  | zero => intro e h; exact absurd h.1 (lt_irrefl 0)
  | succ t ih =>
    intro e h
    by_cases ht : t = 0
    · subst ht
      have h0 := h.2.1 0 rfl
      simp only [edgeSites, Finset.mem_Icc] at h0
      have he0 : (e 0).val = 0 := by omega
      have hN : 0 < n + 1 - K := (e 0).pos
      refine ⟨K, ?_, by omega, by omega⟩
      ext v
      simp only [growthUnion, Finset.mem_biUnion, Finset.mem_univ, true_and, edgeSites,
        Finset.mem_Icc]
      constructor
      · rintro ⟨r, hr⟩
        have : r = 0 := Fin.ext (by have := r.isLt; simp)
        subst this
        omega
      · intro hv
        exact ⟨0, by omega⟩
    · rw [← Fin.snoc_init_self e] at h ⊢
      obtain ⟨hv, hmeet⟩ := valid_init K t (n + 1 - K) (by omega) (Fin.init e) (e (Fin.last t)) h
      obtain ⟨m, hm, hmn, hm1⟩ := ih (Fin.init e) hv
      rw [hm] at hmeet
      obtain ⟨v, hv1⟩ := hmeet
      rw [Finset.mem_inter] at hv1
      simp only [edgeSites, Finset.mem_Icc] at hv1
      have hx := (e (Fin.last t)).isLt
      refine ⟨max m ((e (Fin.last t)).val + 1 + K - 1), ?_, ?_, ?_⟩
      · rw [union_snoc, hm, edgeSites, Icc_union _ _ _ (by omega) (by omega)]
      · omega
      · omega

lemma sum_GS (hK : 2 ≤ K) (t : ℕ) (F : (Fin t → Fin (n + 1 - K)) → Op n) :
    ∑ ℓ ∈ Finset.range (n + 1), ∑ e ∈ growthSeqs K n t ℓ, F e =
      ∑ e ∈ Finset.univ.filter (fun e : Fin t → Fin (n + 1 - K) =>
        IsValidGrowth K (fun r => (e r).val + 1)), F e := by
  rw [← Finset.sum_biUnion]
  · apply Finset.sum_congr _ (fun _ _ => rfl)
    ext e
    simp only [Finset.mem_biUnion, Finset.mem_range, growthSeqs, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨ℓ, _, hv, _⟩; exact hv
    · intro hv
      obtain ⟨m, hm, hmn, _⟩ := valid_interval hK t e hv
      exact ⟨m, by omega, hv, hm⟩
  · intro ℓ₁ _ ℓ₂ _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro e h1 h2
    simp only [growthSeqs, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    apply hne
    have := h1.2.symm.trans h2.2
    by_cases hz : ℓ₁ = 0
    · by_cases hz2 : ℓ₂ = 0
      · omega
      · have : ℓ₂ ∈ Finset.Icc 1 ℓ₁ := by rw [this]; simp; omega
        simp at this; omega
    · have h3 : ℓ₁ ∈ Finset.Icc 1 ℓ₂ := by rw [← this]; simp; omega
      have h4 : ℓ₂ ∈ Finset.Icc 1 ℓ₁ := by
        rw [this]; simp at h3 ⊢; omega
      simp at h3 h4
      omega

end growth2


section chains

variable {K : ℕ}

/-- the operator `W_{j_t} ∘ ⋯ ∘ W_{j_1}(I)` along an index sequence -/
noncomputable def chain (H : KLocalLine n K) {t : ℕ} (e : Fin t → Fin (n + 1 - K)) : Op n :=
  (List.ofFn (fun s => (e s).val + 1)).foldl (fun Z j => H.arakiStep j Z) 1

lemma chain_snoc (H : KLocalLine n K) {t : ℕ} (e : Fin t → Fin (n + 1 - K)) (x : Fin (n + 1 - K)) :
    chain H (Fin.snoc e x : Fin (t + 1) → Fin (n + 1 - K)) = H.arakiStep (x.val + 1) (chain H e) := by
  unfold chain
  rw [List.ofFn_succ', List.concat_eq_append, List.foldl_append]
  simp [Fin.snoc_castSucc, Fin.snoc_last]

lemma arakiStep_sum (H : KLocalLine n K) (j : ℕ) {ι : Type} (s : Finset ι) (f : ι → Op n) :
    H.arakiStep j (∑ i ∈ s, f i) = ∑ i ∈ s, H.arakiStep j (f i) := by
  unfold KLocalLine.arakiStep
  split_ifs
  · rw [Finset.mul_sum]
  · rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]

lemma arakiStep_zero (H : KLocalLine n K) (j : ℕ) : H.arakiStep j 0 = 0 := by
  unfold KLocalLine.arakiStep; split_ifs <;> simp

lemma sum_Icc_fin (N : ℕ) (g : ℕ → Op n) :
    ∑ j ∈ Finset.Icc 1 N, g j = ∑ x : Fin N, g (x.val + 1) := by
  rw [Finset.sum_bij' (fun j _ => (⟨j - 1, by simp at *; omega⟩ : Fin N)) (fun x _ => x.val + 1)]
  · intro j _; simp
  · intro x _; simp
  · intro j hj; simp at hj ⊢; omega
  · intro x _; simp
  · intro j hj; simp at hj ⊢; congr 1; omega

lemma chain_supp (H : KLocalLine n K) {t : ℕ} (e : Fin t → Fin (n + 1 - K)) (m : ℕ)
    (hm : growthUnion K (fun r => (e r).val + 1) = Finset.Icc 1 m) :
    IsSupportedOn (chain H e) (prefixSet n m) ∧ opNorm (chain H e) ≤ 2 ^ t := by
  have hK : 2 ≤ K := H.two_le
  have := foldl_bound H m (List.ofFn (fun s => (e s).val + 1)) 1 1 (by
    intro j hj
    rw [List.mem_ofFn] at hj
    obtain ⟨s, rfl⟩ := hj
    refine ⟨?_, ?_⟩
    · simp only [Finset.mem_Icc]; have := (e s).isLt; omega
    · have hsub : edgeSites K ((e s).val + 1) ⊆ Finset.Icc 1 m := by
        rw [← hm]
        exact Finset.subset_biUnion_of_mem (fun r => edgeSites K ((e r).val + 1)) (Finset.mem_univ s)
      have hmem : (e s).val + 1 + K - 1 ∈ edgeSites K ((e s).val + 1) := by
        simp only [edgeSites, Finset.mem_Icc]; omega
      have := hsub hmem
      simp only [Finset.mem_Icc] at this
      omega) (supp_one _) opNorm_one
  simpa [chain, List.length_ofFn] using this

lemma vanish (H : KLocalLine n K) {t : ℕ} (e : Fin t → Fin (n + 1 - K)) (x : Fin (n + 1 - K))
    (m : ℕ) (hm : growthUnion K (fun r => (e r).val + 1) = Finset.Icc 1 m) (hm1 : 1 ≤ m)
    (hmeet : ¬ (edgeSites K (x.val + 1) ∩ growthUnion K (fun r => (e r).val + 1)).Nonempty) :
    H.arakiStep (x.val + 1) (chain H e) = 0 := by
  have hK : 2 ≤ K := H.two_le
  rw [hm] at hmeet
  have hx : m < x.val + 1 := by
    by_contra hc
    push Not at hc
    apply hmeet
    refine ⟨x.val + 1, ?_⟩
    simp only [Finset.mem_inter, edgeSites, Finset.mem_Icc]
    omega
  unfold KLocalLine.arakiStep
  rw [if_neg (by omega)]
  rw [sub_eq_zero]
  apply supp_comm (H.supported (x.val + 1) (by simp only [Finset.mem_Icc]; have := x.isLt; omega))
    (chain_supp H e m hm).1
  rw [Set.disjoint_left]
  intro i hi1 hi2
  simp only [siteSet, prefixSet, Set.mem_setOf_eq] at hi1 hi2
  omega

end chains


section msum

variable {K : ℕ}

/-- the valid growth sequences of length `t` -/
noncomputable def Vset (K n t : ℕ) : Finset (Fin t → Fin (n + 1 - K)) :=
  Finset.univ.filter (fun e => IsValidGrowth K (fun r => (e r).val + 1))

def snocEq (t : ℕ) (α : Type) : (Fin t → α) × α ≃ (Fin (t + 1) → α) where
  toFun p := Fin.snoc p.1 p.2
  invFun e := (Fin.init e, e (Fin.last t))
  left_inv p := by simp [Fin.init_snoc, Fin.snoc_last]
  right_inv e := Fin.snoc_init_self e

lemma snoc_valid_iff (H : KLocalLine n K) {t : ℕ} (ht : 1 ≤ t) (e : Fin t → Fin (n + 1 - K))
    (x : Fin (n + 1 - K)) :
    IsValidGrowth K (fun r : Fin (t + 1) =>
        ((Fin.snoc e x : Fin (t + 1) → Fin (n + 1 - K)) r).val + 1) ↔
      IsValidGrowth K (fun r => (e r).val + 1) ∧
        (edgeSites K (x.val + 1) ∩ growthUnion K (fun r => (e r).val + 1)).Nonempty := by
  constructor
  · exact valid_init K t _ ht e x
  · rintro ⟨hv, hmeet⟩
    obtain ⟨m, hm, _, _⟩ := valid_interval H.two_le t e hv
    apply valid_snoc K t _ ht (by have := H.two_le; omega) e x m hv hm
    rw [hm] at hmeet
    obtain ⟨v, hv'⟩ := hmeet
    simp only [Finset.mem_inter, edgeSites, Finset.mem_Icc] at hv'
    omega

lemma M_step (H : KLocalLine n K) {t : ℕ} (ht : 1 ≤ t) :
    ∑ e' ∈ Vset K n (t + 1), chain H e' =
      ∑ j ∈ Finset.Icc 1 (n + 1 - K), H.arakiStep j (∑ e ∈ Vset K n t, chain H e) := by
  simp only [arakiStep_sum]
  rw [Finset.sum_comm]
  have hR : ∀ e ∈ Vset K n t, ∑ j ∈ Finset.Icc 1 (n + 1 - K), H.arakiStep j (chain H e) =
      ∑ x : Fin (n + 1 - K), (if (edgeSites K (x.val + 1) ∩
        growthUnion K (fun r => (e r).val + 1)).Nonempty then
          chain H (Fin.snoc e x : Fin (t + 1) → Fin (n + 1 - K)) else 0) := by
    intro e he
    rw [sum_Icc_fin]
    apply Finset.sum_congr rfl
    intro x _
    simp only [Vset, Finset.mem_filter, Finset.mem_univ, true_and] at he
    split_ifs with hmeet
    · rw [chain_snoc]
    · obtain ⟨m, hm, _, hm1⟩ := valid_interval H.two_le t e he
      exact vanish H e x m hm hm1 hmeet
  rw [Finset.sum_congr rfl hR]
  -- the left-hand side
  unfold Vset
  rw [Finset.sum_filter, ← Fintype.sum_equiv (snocEq t (Fin (n + 1 - K)))
    (fun p => if IsValidGrowth K (fun r : Fin (t + 1) =>
      ((Fin.snoc p.1 p.2 : Fin (t + 1) → Fin (n + 1 - K)) r).val + 1)
        then chain H (Fin.snoc p.1 p.2 : Fin (t + 1) → Fin (n + 1 - K)) else 0) _ (fun p => rfl)]
  rw [Fintype.sum_prod_type, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e _
  by_cases hv : IsValidGrowth K (fun r => (e r).val + 1)
  · rw [if_pos hv]
    apply Finset.sum_congr rfl
    intro x _
    rw [snoc_valid_iff H ht e x]
    by_cases hmeet : (edgeSites K (x.val + 1) ∩ growthUnion K (fun r => (e r).val + 1)).Nonempty
    · rw [if_pos ⟨hv, hmeet⟩, if_pos hmeet]
    · rw [if_neg (fun h => hmeet h.2), if_neg hmeet]
  · rw [if_neg hv]
    apply Finset.sum_eq_zero
    intro x _
    rw [snoc_valid_iff H ht e x, if_neg (fun h => hv h.1)]

lemma valid_one (K : ℕ) (hK : 2 ≤ K) (x : Fin (n + 1 - K)) :
    IsValidGrowth K (fun _ : Fin 1 => x.val + 1) ↔ x.val = 0 := by
  constructor
  · intro h
    have := h.2.1 0 rfl
    simp only [edgeSites, Finset.mem_Icc] at this
    omega
  · intro hx
    refine ⟨Nat.one_pos, ?_, ?_⟩
    · intro s _
      simp only [edgeSites, Finset.mem_Icc]
      omega
    · intro s hs
      exfalso
      have := s.isLt
      omega

lemma M_base (H : KLocalLine n K) :
    ∑ e ∈ Vset K n 1, chain H e = ∑ j ∈ Finset.Icc 1 (n + 1 - K), H.arakiStep j 1 := by
  have hK := H.two_le
  rw [sum_Icc_fin]
  unfold Vset
  rw [Finset.sum_filter, ← Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin (n + 1 - K))).symm
    (fun x => if IsValidGrowth K (fun _ : Fin 1 => x.val + 1)
      then chain H (fun _ : Fin 1 => x) else 0) _ (fun x => rfl)]
  apply Finset.sum_congr rfl
  intro x _
  rw [valid_one K hK x]
  have hc : chain H (fun _ : Fin 1 => x) = H.arakiStep (x.val + 1) 1 := by
    simp [chain]
  rw [hc]
  split_ifs with hx
  · rfl
  · unfold KLocalLine.arakiStep
    rw [if_neg (by omega)]
    simp

lemma M_iter (H : KLocalLine n K) : ∀ t : ℕ, 1 ≤ t →
    ∑ e ∈ Vset K n t, chain H e =
      (fun Z => ∑ j ∈ Finset.Icc 1 (n + 1 - K), H.arakiStep j Z)^[t] 1 := by
  intro t ht
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases h0 : t = 0
    · subst h0
      rw [M_base]
      rfl
    · rw [M_step H (by omega), ih (by omega), Function.iterate_succ_apply']

end msum


section trunc

variable {K : ℕ}

lemma W_eq_u (H : KLocalLine n K) (u : ℕ) (hu : K ≤ u) (Y : Op n) :
    ∑ j ∈ (Finset.Icc 1 (n + 1 - K)).filter (fun j => j + K ≤ u + 1), H.arakiStep j Y =
      H.hamPrefix u * Y - Y * (H.hamPrefix u - H.hamFirst) := by
  have hK : 2 ≤ K := H.two_le
  have hfirst : (Finset.Icc 1 (n + 1 - K)).filter (fun j => 1 ∈ Finset.Icc j (j + K - 1)) =
      ((Finset.Icc 1 (n + 1 - K)).filter (fun j => j + K ≤ u + 1)).filter (fun j => j = 1) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by omega⟩, by omega⟩
    · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, by omega⟩
  have hstep : ∀ j, H.arakiStep j Y =
      (H.term j * Y - Y * H.term j) + (if j = 1 then Y * H.term j else 0) := by
    intro j
    unfold KLocalLine.arakiStep
    by_cases h : j = 1
    · subst h; simp
    · simp [h]
  simp only [hstep]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    ← Finset.sum_filter]
  unfold KLocalLine.hamFirst KLocalLine.hamPrefix
  rw [hfirst, mul_sub, Finset.mul_sum (s := ((Finset.Icc 1 (n + 1 - K)).filter
    (fun j => j + K ≤ u + 1)).filter (fun j => j = 1))]
  abel

/-- valid growth sequences all of whose edges lie in `[u]` -/
noncomputable def VsetU (K n t u : ℕ) : Finset (Fin t → Fin (n + 1 - K)) :=
  Finset.univ.filter (fun e => IsValidGrowth K (fun r => (e r).val + 1) ∧ ∀ s, (e s).val + K ≤ u)

lemma sum_GS_u (hK : 2 ≤ K) (t u : ℕ) (hu : u ≤ n) (F : (Fin t → Fin (n + 1 - K)) → Op n) :
    ∑ ℓ ∈ Finset.range (u + 1), ∑ e ∈ growthSeqs K n t ℓ, F e = ∑ e ∈ VsetU K n t u, F e := by
  rw [← Finset.sum_biUnion]
  · apply Finset.sum_congr _ (fun _ _ => rfl)
    ext e
    simp only [Finset.mem_biUnion, Finset.mem_range, growthSeqs, VsetU, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨ℓ, hℓ, hv, hU⟩
      refine ⟨hv, fun s => ?_⟩
      have hsub : edgeSites K ((e s).val + 1) ⊆ Finset.Icc 1 ℓ := by
        rw [← hU]
        exact Finset.subset_biUnion_of_mem (fun r => edgeSites K ((e r).val + 1)) (Finset.mem_univ s)
      have hmem : (e s).val + 1 + K - 1 ∈ edgeSites K ((e s).val + 1) := by
        simp only [edgeSites, Finset.mem_Icc]; omega
      have := hsub hmem
      simp only [Finset.mem_Icc] at this
      omega
    · rintro ⟨hv, hb⟩
      obtain ⟨m, hm, hmn, hm1⟩ := valid_interval hK t e hv
      refine ⟨m, ?_, hv, hm⟩
      have : m ∈ growthUnion K (fun r => (e r).val + 1) := by rw [hm]; simp; omega
      simp only [growthUnion, Finset.mem_biUnion, Finset.mem_univ, true_and, edgeSites,
        Finset.mem_Icc] at this
      obtain ⟨s, hs⟩ := this
      have := hb s
      omega
  · intro ℓ₁ _ ℓ₂ _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro e h1 h2
    simp only [growthSeqs, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    apply hne
    have := h1.2.symm.trans h2.2
    by_cases hz : ℓ₁ = 0
    · by_cases hz2 : ℓ₂ = 0
      · omega
      · have : ℓ₂ ∈ Finset.Icc 1 ℓ₁ := by rw [this]; simp; omega
        simp at this; omega
    · have h3 : ℓ₁ ∈ Finset.Icc 1 ℓ₂ := by rw [← this]; simp; omega
      have h4 : ℓ₂ ∈ Finset.Icc 1 ℓ₁ := by
        rw [this]; simp at h3 ⊢; omega
      simp at h3 h4
      omega

lemma snoc_bound_iff {t : ℕ} (e : Fin t → Fin (n + 1 - K)) (x : Fin (n + 1 - K)) (u : ℕ) :
    (∀ s, ((Fin.snoc e x : Fin (t + 1) → Fin (n + 1 - K)) s).val + K ≤ u) ↔
      (∀ s, (e s).val + K ≤ u) ∧ x.val + K ≤ u := by
  constructor
  · intro h
    refine ⟨fun s => ?_, ?_⟩
    · have := h (Fin.castSucc s); simpa [Fin.snoc_castSucc] using this
    · have := h (Fin.last t); simpa [Fin.snoc_last] using this
  · rintro ⟨h1, h2⟩ s
    refine Fin.lastCases ?_ (fun s => ?_) s
    · simpa [Fin.snoc_last] using h2
    · simpa [Fin.snoc_castSucc] using h1 s

lemma sum_filter_fin (N : ℕ) (P : ℕ → Prop) [DecidablePred P] (g : ℕ → Op n) :
    ∑ j ∈ (Finset.Icc 1 N).filter P, g j = ∑ x : Fin N, if P (x.val + 1) then g (x.val + 1) else 0 := by
  rw [Finset.sum_filter, sum_Icc_fin]

lemma M_step_u (H : KLocalLine n K) (u : ℕ) {t : ℕ} (ht : 1 ≤ t) :
    ∑ e' ∈ VsetU K n (t + 1) u, chain H e' =
      ∑ j ∈ (Finset.Icc 1 (n + 1 - K)).filter (fun j => j + K ≤ u + 1),
        H.arakiStep j (∑ e ∈ VsetU K n t u, chain H e) := by
  simp only [arakiStep_sum]
  rw [Finset.sum_comm]
  have hR : ∀ e ∈ VsetU K n t u,
      ∑ j ∈ (Finset.Icc 1 (n + 1 - K)).filter (fun j => j + K ≤ u + 1), H.arakiStep j (chain H e) =
      ∑ x : Fin (n + 1 - K), (if ((edgeSites K (x.val + 1) ∩
        growthUnion K (fun r => (e r).val + 1)).Nonempty ∧ x.val + K ≤ u) then
          chain H (Fin.snoc e x : Fin (t + 1) → Fin (n + 1 - K)) else 0) := by
    intro e he
    rw [sum_filter_fin]
    apply Finset.sum_congr rfl
    intro x _
    simp only [VsetU, Finset.mem_filter, Finset.mem_univ, true_and] at he
    by_cases hxu : x.val + 1 + K ≤ u + 1
    · rw [if_pos hxu]
      by_cases hmeet : (edgeSites K (x.val + 1) ∩ growthUnion K (fun r => (e r).val + 1)).Nonempty
      · rw [if_pos ⟨hmeet, by omega⟩, chain_snoc]
      · rw [if_neg (fun h => hmeet h.1)]
        obtain ⟨m, hm, _, hm1⟩ := valid_interval H.two_le t e he.1
        exact vanish H e x m hm hm1 hmeet
    · rw [if_neg hxu, if_neg (fun h => hxu (by omega))]
  rw [Finset.sum_congr rfl hR]
  unfold VsetU
  rw [Finset.sum_filter, ← Fintype.sum_equiv (snocEq t (Fin (n + 1 - K)))
    (fun p => if (IsValidGrowth K (fun r : Fin (t + 1) =>
      ((Fin.snoc p.1 p.2 : Fin (t + 1) → Fin (n + 1 - K)) r).val + 1) ∧
        ∀ s, ((Fin.snoc p.1 p.2 : Fin (t + 1) → Fin (n + 1 - K)) s).val + K ≤ u)
        then chain H (Fin.snoc p.1 p.2 : Fin (t + 1) → Fin (n + 1 - K)) else 0) _ (fun p => rfl)]
  rw [Fintype.sum_prod_type, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e _
  by_cases hv : IsValidGrowth K (fun r => (e r).val + 1) ∧ ∀ s, (e s).val + K ≤ u
  · rw [if_pos hv]
    apply Finset.sum_congr rfl
    intro x _
    have hi1 := snoc_valid_iff H ht e x
    have hi2 := snoc_bound_iff e x u
    by_cases hc : (edgeSites K (x.val + 1) ∩ growthUnion K (fun r => (e r).val + 1)).Nonempty ∧
        x.val + K ≤ u
    · rw [if_pos ⟨hi1.mpr ⟨hv.1, hc.1⟩, hi2.mpr ⟨hv.2, hc.2⟩⟩, if_pos hc]
    · rw [if_neg (fun h => hc ⟨(hi1.mp h.1).2, (hi2.mp h.2).2⟩), if_neg hc]
  · rw [if_neg hv]
    apply Finset.sum_eq_zero
    intro x _
    have hi1 := snoc_valid_iff H ht e x
    have hi2 := snoc_bound_iff e x u
    rw [if_neg (fun h => hv ⟨(hi1.mp h.1).1, (hi2.mp h.2).1⟩)]

lemma M_base_u (H : KLocalLine n K) (u : ℕ) :
    ∑ e ∈ VsetU K n 1 u, chain H e =
      ∑ j ∈ (Finset.Icc 1 (n + 1 - K)).filter (fun j => j + K ≤ u + 1), H.arakiStep j 1 := by
  have hK := H.two_le
  rw [sum_filter_fin]
  unfold VsetU
  rw [Finset.sum_filter, ← Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin (n + 1 - K))).symm
    (fun x => if (IsValidGrowth K (fun _ : Fin 1 => x.val + 1) ∧ ∀ _s : Fin 1, x.val + K ≤ u)
      then chain H (fun _ : Fin 1 => x) else 0) _ (fun x => rfl)]
  apply Finset.sum_congr rfl
  intro x _
  rw [valid_one K hK x]
  have hc : chain H (fun _ : Fin 1 => x) = H.arakiStep (x.val + 1) 1 := by
    simp [chain]
  rw [hc]
  by_cases hx : x.val = 0
  · by_cases hu : x.val + K ≤ u
    · rw [if_pos ⟨hx, fun _ => hu⟩, if_pos (by omega)]
    · rw [if_neg (fun h => hu (h.2 0)), if_neg (by omega)]
  · rw [if_neg (fun h => hx h.1)]
    have : H.arakiStep (x.val + 1) 1 = 0 := by
      unfold KLocalLine.arakiStep
      rw [if_neg (by omega)]
      simp
    rw [this]
    split_ifs <;> rfl

lemma M_iter_u (H : KLocalLine n K) (u : ℕ) : ∀ t : ℕ, 1 ≤ t →
    ∑ e ∈ VsetU K n t u, chain H e =
      (fun Z => ∑ j ∈ (Finset.Icc 1 (n + 1 - K)).filter (fun j => j + K ≤ u + 1),
        H.arakiStep j Z)^[t] 1 := by
  intro t ht
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases h0 : t = 0
    · subst h0
      rw [M_base_u]
      rfl
    · rw [M_step_u H u (by omega), ih (by omega), Function.iterate_succ_apply']

lemma key_u (H : KLocalLine n K) (u : ℕ) (hKu : K ≤ u) (hun : u ≤ n) (t : ℕ) (ht : 1 ≤ t) :
    ∑ ℓ ∈ Finset.range (u + 1), H.arakiTerm t ℓ =
      ∑ k ∈ Finset.range (t + 1), ((t.choose k : ℕ) : ℂ) •
        ((-H.hamPrefix u) ^ k * (H.hamPrefix u - H.hamFirst) ^ (t - k)) := by
  have hterm : ∀ t ℓ, H.arakiTerm t ℓ = ∑ e ∈ growthSeqs K n t ℓ, ((-1 : ℂ) ^ t) • chain H e :=
    fun t ℓ => rfl
  simp only [hterm, ← Finset.smul_sum]
  rw [sum_GS_u H.two_le t u hun (fun e => chain H e), M_iter_u H u t ht]
  have hW : (fun Z => ∑ j ∈ (Finset.Icc 1 (n + 1 - K)).filter (fun j => j + K ≤ u + 1),
      H.arakiStep j Z) = (fun Z => H.hamPrefix u * Z - Z * (H.hamPrefix u - H.hamFirst)) :=
    funext (fun Z => W_eq_u H u hKu Z)
  rw [hW, binom]
  simp only [mul_one]

end trunc


section conj

lemma binomAd (B Y : Op n) (τ : ℕ) :
    (fun Z => B * Z - Z * B)^[τ] Y =
      ∑ k ∈ Finset.range (τ + 1), ((τ.choose k : ℕ) : ℂ) • (B ^ k * Y * (-B) ^ (τ - k)) := by
  set x : Module.End ℂ (Op n) := LinearMap.mulLeft ℂ B with hx
  set y : Module.End ℂ (Op n) := LinearMap.mulRight ℂ (-B) with hy
  have hcomm : Commute x y := LinearMap.commute_mulLeft_right B (-B)
  have hxy : ∀ Z, (x + y) Z = B * Z - Z * B := by
    intro Z
    simp [hx, hy]
    abel
  have hit : ∀ m : ℕ, ((x + y) ^ m) Y = (fun Z => B * Z - Z * B)^[m] Y := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', Module.End.mul_apply, ih, hxy, Function.iterate_succ_apply']
  rw [← hit, hcomm.add_pow, LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [Module.End.mul_apply, Module.End.mul_apply]
  rw [show ((τ.choose k : ℕ) : Module.End ℂ (Op n)) = ((τ.choose k : ℕ) : ℂ) • (1 : Module.End ℂ (Op n)) by
    rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul, mul_one]]
  simp only [LinearMap.smul_apply, Module.End.one_apply, map_smul, hx, hy,
    LinearMap.pow_mulLeft, LinearMap.pow_mulRight, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
  rw [mul_assoc]

lemma scal_eq2 (β : ℝ) (t k : ℕ) (hkt : k ≤ t) :
    (k ! : ℂ)⁻¹ * (β : ℂ) ^ k * (((t - k) ! : ℂ)⁻¹ * (β : ℂ) ^ (t - k)) =
      (((β ^ t / (t ! : ℝ)) : ℝ) : ℂ) * ((t.choose k : ℕ) : ℂ) := by
  rw [Nat.cast_choose ℂ hkt]
  have h1 : (k ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have h2 : ((t - k) ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (t - k)
  have h3 : (t ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero t
  have hpow : (β : ℂ) ^ t = (β : ℂ) ^ k * (β : ℂ) ^ (t - k) := by
    rw [← pow_add, Nat.add_sub_cancel' hkt]
  push_cast
  rw [hpow]
  field_simp

open scoped Matrix.Norms.Operator in
lemma conj_series0 (B Y : Op n) (β : ℝ) :
    HasSum (fun τ : ℕ => ∑ k ∈ Finset.range (τ + 1),
        (((k ! : ℂ)⁻¹ • ((β : ℂ) • B) ^ k) * Y) * (((τ - k) ! : ℂ)⁻¹ • ((β : ℂ) • (-B)) ^ (τ - k)))
      (NormedSpace.exp ((β : ℂ) • B) * Y * NormedSpace.exp ((β : ℂ) • (-B))) := by
  have h1 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) ((β : ℂ) • B)
  have h2 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) ((β : ℂ) • (-B))
  have hs1 := NormedSpace.norm_expSeries_summable' (𝕂 := ℂ) ((β : ℂ) • B)
  have hs2 := NormedSpace.norm_expSeries_summable' (𝕂 := ℂ) ((β : ℂ) • (-B))
  have hs1' : Summable (fun k : ℕ => ‖((k ! : ℂ)⁻¹ • ((β : ℂ) • B) ^ k) * Y‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => norm_mul_le _ _)
      (hs1.mul_right ‖Y‖)
  have := hasSum_sum_range_mul_of_summable_norm hs1' hs2
  rw [(h1.mul_right Y).tsum_eq, h2.tsum_eq] at this
  exact this

lemma conj_series (B Y : Op n) (β : ℝ) :
    HasSum (fun τ : ℕ => (((β ^ τ / (τ ! : ℝ)) : ℝ) : ℂ) • (fun Z => B * Z - Z * B)^[τ] Y)
      (NormedSpace.exp ((β : ℂ) • B) * Y * NormedSpace.exp ((-(β : ℂ)) • B)) := by
  have h := conj_series0 B Y β
  have hB : (β : ℂ) • (-B) = (-(β : ℂ)) • B := by rw [smul_neg, neg_smul]
  rw [hB] at h
  convert h using 1
  funext τ
  rw [binomAd, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hkt : k ≤ τ := by simp at hk; omega
  rw [← hB, smul_pow, smul_pow]
  simp only [mul_smul_comm, smul_mul_assoc, smul_smul]
  congr 1
  rw [← scal_eq2 β τ k hkt]
  ring

end conj


section cont

variable {K : ℕ}

lemma commChain_snoc (H : KLocalLine n K) {τ : ℕ} (i : Fin τ → Fin (n + 1 - K))
    (x : Fin (n + 1 - K)) (Y : Op n) :
    H.commChain (Fin.snoc i x : Fin (τ + 1) → Fin (n + 1 - K)) Y =
      H.term (x.val + 1) * H.commChain i Y - H.commChain i Y * H.term (x.val + 1) := by
  unfold KLocalLine.commChain
  rw [List.ofFn_succ', List.concat_eq_append, List.foldl_append]
  simp [Fin.snoc_castSucc, Fin.snoc_last]

lemma commChain_sum (H : KLocalLine n K) {τ : ℕ} (i : Fin τ → Fin (n + 1 - K)) {ι : Type}
    (s : Finset ι) (f : ι → Op n) :
    H.commChain i (∑ a ∈ s, f a) = ∑ a ∈ s, H.commChain i (f a) := by
  unfold KLocalLine.commChain
  induction (List.ofFn (fun s => (i s).val + 1)) generalizing f with
  | nil => simp
  | cons j l ih =>
    simp only [List.foldl_cons]
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact ih (fun a => H.term j * f a - f a * H.term j)

/-- the conditions defining the continuation sequences from `[λ]` with edges inside `[u]` -/
def ContCond (K n τ lam u : ℕ) (i : Fin τ → Fin (n + 1 - K)) : Prop :=
  (∀ s, 1 ≤ (i s).val) ∧
    (∀ s : Fin τ, (edgeSites K ((i s).val + 1) ∩
        (Finset.Icc 1 lam ∪ (Finset.univ.filter (fun r : Fin τ => r < s)).biUnion
          (fun r => edgeSites K ((i r).val + 1)))).Nonempty) ∧
    (∀ s, (i s).val + K ≤ u)

noncomputable def CsetU (K n τ lam u : ℕ) : Finset (Fin τ → Fin (n + 1 - K)) :=
  Finset.univ.filter (fun i => ContCond K n τ lam u i)

lemma prior_castSucc {τ N' : ℕ} (i : Fin τ → Fin N') (x : Fin N') (r : Fin τ) :
    (Finset.univ.filter (fun r' : Fin (τ + 1) => r' < Fin.castSucc r)).biUnion
        (fun r' => edgeSites K (((Fin.snoc i x : Fin (τ + 1) → Fin N') r').val + 1)) =
      (Finset.univ.filter (fun r'' : Fin τ => r'' < r)).biUnion
        (fun r'' => edgeSites K ((i r'').val + 1)) := by
  ext v
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨q, hq, hv⟩
    have hq2 : q.val < τ := by
      have := Fin.lt_def.mp hq; simp at this; omega
    refine ⟨⟨q.val, hq2⟩, ?_, ?_⟩
    · rw [Fin.lt_def] at hq ⊢; simpa using hq
    · have hc : q = Fin.castSucc ⟨q.val, hq2⟩ := Fin.ext rfl
      rw [hc, Fin.snoc_castSucc] at hv
      exact hv
  · rintro ⟨q, hq, hv⟩
    refine ⟨Fin.castSucc q, ?_, ?_⟩
    · rw [Fin.lt_def] at hq ⊢; simpa using hq
    · rw [Fin.snoc_castSucc]; exact hv

lemma prior_last {τ N' : ℕ} (i : Fin τ → Fin N') (x : Fin N') :
    (Finset.univ.filter (fun r' : Fin (τ + 1) => r' < Fin.last τ)).biUnion
        (fun r' => edgeSites K (((Fin.snoc i x : Fin (τ + 1) → Fin N') r').val + 1)) =
      Finset.univ.biUnion (fun r'' : Fin τ => edgeSites K ((i r'').val + 1)) := by
  ext v
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨q, hq, hv⟩
    have hq2 : q.val < τ := by
      have := Fin.lt_def.mp hq; simpa using this
    refine ⟨⟨q.val, hq2⟩, ?_⟩
    have hc : q = Fin.castSucc ⟨q.val, hq2⟩ := Fin.ext rfl
    rw [hc, Fin.snoc_castSucc] at hv
    exact hv
  · rintro ⟨q, hv⟩
    refine ⟨Fin.castSucc q, ?_, ?_⟩
    · rw [Fin.lt_def]; simp
    · rw [Fin.snoc_castSucc]; exact hv

lemma cont_snoc_iff {τ : ℕ} (lam u : ℕ) (i : Fin τ → Fin (n + 1 - K)) (x : Fin (n + 1 - K)) :
    ContCond K n (τ + 1) lam u (Fin.snoc i x : Fin (τ + 1) → Fin (n + 1 - K)) ↔
      ContCond K n τ lam u i ∧ 1 ≤ x.val ∧
        (edgeSites K (x.val + 1) ∩ (Finset.Icc 1 lam ∪
          Finset.univ.biUnion (fun r : Fin τ => edgeSites K ((i r).val + 1)))).Nonempty ∧
        x.val + K ≤ u := by
  unfold ContCond
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨fun s => ?_, fun s => ?_, fun s => ?_⟩, ?_, ?_, ?_⟩
    · have := h1 (Fin.castSucc s); simpa [Fin.snoc_castSucc] using this
    · have := h2 (Fin.castSucc s)
      rw [prior_castSucc, Fin.snoc_castSucc] at this
      exact this
    · have := h3 (Fin.castSucc s); simpa [Fin.snoc_castSucc] using this
    · have := h1 (Fin.last τ); simpa [Fin.snoc_last] using this
    · have := h2 (Fin.last τ)
      rw [prior_last, Fin.snoc_last] at this
      exact this
    · have := h3 (Fin.last τ); simpa [Fin.snoc_last] using this
  · rintro ⟨⟨h1, h2, h3⟩, hx1, hx2, hx3⟩
    refine ⟨fun s => ?_, fun s => ?_, fun s => ?_⟩
    · refine Fin.lastCases ?_ (fun s => ?_) s
      · simpa [Fin.snoc_last] using hx1
      · simpa [Fin.snoc_castSucc] using h1 s
    · refine Fin.lastCases ?_ (fun s => ?_) s
      · rw [prior_last, Fin.snoc_last]; exact hx2
      · rw [prior_castSucc, Fin.snoc_castSucc]; exact h2 s
    · refine Fin.lastCases ?_ (fun s => ?_) s
      · simpa [Fin.snoc_last] using hx3
      · simpa [Fin.snoc_castSucc] using h3 s

lemma cunion_snoc {τ N' : ℕ} (lam : ℕ) (i : Fin τ → Fin N') (x : Fin N') :
    Finset.Icc 1 lam ∪ Finset.univ.biUnion
        (fun r : Fin (τ + 1) => edgeSites K (((Fin.snoc i x : Fin (τ + 1) → Fin N') r).val + 1)) =
      (Finset.Icc 1 lam ∪ Finset.univ.biUnion (fun r : Fin τ => edgeSites K ((i r).val + 1))) ∪
        edgeSites K (x.val + 1) := by
  have := union_snoc K τ N' i x
  unfold growthUnion at this
  rw [this, Finset.union_assoc]

lemma cont_interval (hK : 2 ≤ K) (lam u : ℕ) (hlam : 1 ≤ lam) : ∀ (τ : ℕ) (i : Fin τ → Fin (n + 1 - K)),
    ContCond K n τ lam u i →
      ∃ c, Finset.Icc 1 lam ∪ Finset.univ.biUnion (fun r : Fin τ => edgeSites K ((i r).val + 1)) =
        Finset.Icc 1 c ∧ lam ≤ c ∧ (lam ≤ u → c ≤ u) := by
  intro τ
  induction τ with
  | zero =>
    intro i _
    refine ⟨lam, by simp, le_refl _, fun h => h⟩
  | succ τ ih =>
    intro i hi
    rw [← Fin.snoc_init_self i] at hi ⊢
    obtain ⟨hinit, hx1, hmeet, hxu⟩ := (cont_snoc_iff lam u (Fin.init i) (i (Fin.last τ))).mp hi
    obtain ⟨c, hc, hlc, hcu⟩ := ih (Fin.init i) hinit
    rw [cunion_snoc, hc]
    rw [hc] at hmeet
    obtain ⟨v, hv⟩ := hmeet
    simp only [Finset.mem_inter, edgeSites, Finset.mem_Icc] at hv
    refine ⟨max c ((i (Fin.last τ)).val + 1 + K - 1), ?_, ?_, ?_⟩
    · rw [edgeSites, Icc_union _ _ _ (by omega) (by omega)]
    · omega
    · intro h; have := hcu h; omega

lemma commChain_supp (H : KLocalLine n K) (c : ℕ) :
    ∀ (l : List ℕ) (Y : Op n),
      (∀ j ∈ l, j ∈ Finset.Icc 1 (n + 1 - K) ∧ j + K - 1 ≤ c) →
      IsSupportedOn Y (prefixSet n c) →
      IsSupportedOn (l.foldl (fun Z j => H.term j * Z - Z * H.term j) Y) (prefixSet n c) := by
  intro l
  induction l with
  | nil => intro Y _ hY; simpa using hY
  | cons j l ih =>
    intro Y hl hY
    have hj := hl j (List.mem_cons_self)
    have hHs : IsSupportedOn (H.term j) (prefixSet n c) := by
      apply supp_mono (H.supported j hj.1)
      intro v hv
      simp only [siteSet, prefixSet, Set.mem_setOf_eq] at hv ⊢
      have := Finset.mem_Icc.mp hj.1
      omega
    rw [List.foldl_cons]
    exact ih _ (fun j' hj' => hl j' (List.mem_cons_of_mem _ hj'))
      (supp_sub (supp_mul hHs hY) (supp_mul hY hHs))

lemma B_eq (H : KLocalLine n K) (u : ℕ) (hu : K ≤ u) :
    H.hamPrefix u - H.hamFirst =
      ∑ j ∈ (Finset.Icc 1 (n + 1 - K)).filter (fun j => j + K ≤ u + 1 ∧ j ≠ 1), H.term j := by
  have hK : 2 ≤ K := H.two_le
  unfold KLocalLine.hamPrefix KLocalLine.hamFirst
  rw [← Finset.sum_filter_add_sum_filter_not ((Finset.Icc 1 (n + 1 - K)).filter
    (fun j => j + K ≤ u + 1)) (fun j => j ≠ 1)]
  have h1 : ((Finset.Icc 1 (n + 1 - K)).filter (fun j => j + K ≤ u + 1)).filter (fun j => j ≠ 1) =
      (Finset.Icc 1 (n + 1 - K)).filter (fun j => j + K ≤ u + 1 ∧ j ≠ 1) := by
    rw [Finset.filter_filter]
  have h2 : ((Finset.Icc 1 (n + 1 - K)).filter (fun j => j + K ≤ u + 1)).filter (fun j => ¬ j ≠ 1) =
      (Finset.Icc 1 (n + 1 - K)).filter (fun j => 1 ∈ Finset.Icc j (j + K - 1)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Icc, not_not]
    constructor
    · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, by omega⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by omega⟩, by omega⟩
  rw [h1, h2]
  abel

lemma ad_eq (H : KLocalLine n K) (u : ℕ) (hu : K ≤ u) (Z : Op n) :
    (H.hamPrefix u - H.hamFirst) * Z - Z * (H.hamPrefix u - H.hamFirst) =
      ∑ x : Fin (n + 1 - K), if (1 ≤ x.val ∧ x.val + K ≤ u) then
        H.term (x.val + 1) * Z - Z * H.term (x.val + 1) else 0 := by
  rw [B_eq H u hu, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, sum_filter_fin]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : 1 ≤ x.val ∧ x.val + K ≤ u
  · rw [if_pos ⟨by omega, by omega⟩, if_pos h]
  · rw [if_neg (fun h' => h ⟨by omega, by omega⟩), if_neg h]

lemma cont_step (H : KLocalLine n K) (lam u : ℕ) (hlam : 1 ≤ lam) (hlu : lam ≤ u) (hu : K ≤ u)
    (Y : Op n) (hY : IsSupportedOn Y (prefixSet n lam)) (τ : ℕ) :
    ∑ i' ∈ CsetU K n (τ + 1) lam u, H.commChain i' Y =
      (H.hamPrefix u - H.hamFirst) * (∑ i ∈ CsetU K n τ lam u, H.commChain i Y) -
        (∑ i ∈ CsetU K n τ lam u, H.commChain i Y) * (H.hamPrefix u - H.hamFirst) := by
  have hK := H.two_le
  rw [ad_eq H u hu]
  have hsplit : ∀ x : Fin (n + 1 - K), (if (1 ≤ x.val ∧ x.val + K ≤ u) then
      H.term (x.val + 1) * (∑ i ∈ CsetU K n τ lam u, H.commChain i Y) -
        (∑ i ∈ CsetU K n τ lam u, H.commChain i Y) * H.term (x.val + 1) else 0) =
      ∑ i ∈ CsetU K n τ lam u, (if (1 ≤ x.val ∧ x.val + K ≤ u) then
        H.term (x.val + 1) * H.commChain i Y - H.commChain i Y * H.term (x.val + 1) else 0) := by
    intro x
    split_ifs
    · rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    · simp
  rw [Finset.sum_congr rfl (fun x _ => hsplit x)]
  have hR : ∀ x : Fin (n + 1 - K), ∀ i ∈ CsetU K n τ lam u,
      (if (1 ≤ x.val ∧ x.val + K ≤ u) then
        H.term (x.val + 1) * H.commChain i Y - H.commChain i Y * H.term (x.val + 1) else 0) =
      (if (1 ≤ x.val ∧ (edgeSites K (x.val + 1) ∩ (Finset.Icc 1 lam ∪
          Finset.univ.biUnion (fun r : Fin τ => edgeSites K ((i r).val + 1)))).Nonempty ∧
          x.val + K ≤ u) then
        H.commChain (Fin.snoc i x : Fin (τ + 1) → Fin (n + 1 - K)) Y else 0) := by
    intro x i hi
    simp only [CsetU, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    by_cases hx : 1 ≤ x.val ∧ x.val + K ≤ u
    · rw [if_pos hx]
      by_cases hmeet : (edgeSites K (x.val + 1) ∩ (Finset.Icc 1 lam ∪
          Finset.univ.biUnion (fun r : Fin τ => edgeSites K ((i r).val + 1)))).Nonempty
      · rw [if_pos ⟨hx.1, hmeet, hx.2⟩, commChain_snoc]
      · rw [if_neg (fun h => hmeet h.2.1)]
        obtain ⟨c, hc, hlc, _⟩ := cont_interval hK lam u hlam τ i hi
        rw [hc] at hmeet
        have hxc : c < x.val + 1 := by
          by_contra hcon
          push Not at hcon
          apply hmeet
          refine ⟨x.val + 1, ?_⟩
          simp only [Finset.mem_inter, edgeSites, Finset.mem_Icc]
          omega
        rw [sub_eq_zero]
        have hsupp : IsSupportedOn (H.commChain i Y) (prefixSet n c) := by
          apply commChain_supp H c _ Y
          · intro j hj
            rw [List.mem_ofFn] at hj
            obtain ⟨s, rfl⟩ := hj
            refine ⟨?_, ?_⟩
            · simp only [Finset.mem_Icc]; have := (i s).isLt; omega
            · have hsub : edgeSites K ((i s).val + 1) ⊆ Finset.Icc 1 c := by
                rw [← hc]
                intro v hv
                exact Finset.mem_union_right _
                  (Finset.subset_biUnion_of_mem (fun r => edgeSites K ((i r).val + 1))
                    (Finset.mem_univ s) hv)
              have hmem : (i s).val + 1 + K - 1 ∈ edgeSites K ((i s).val + 1) := by
                simp only [edgeSites, Finset.mem_Icc]; omega
              have := hsub hmem
              simp only [Finset.mem_Icc] at this
              omega
          · exact supp_mono hY (by
              intro v hv
              simp only [prefixSet, siteSet, Set.mem_setOf_eq] at hv ⊢
              omega)
        apply supp_comm (H.supported (x.val + 1) (by simp only [Finset.mem_Icc]; have := x.isLt; omega))
          hsupp
        rw [Set.disjoint_left]
        intro v hv1 hv2
        simp only [siteSet, prefixSet, Set.mem_setOf_eq] at hv1 hv2
        omega
    · rw [if_neg hx, if_neg (fun h => hx ⟨h.1, h.2.2⟩)]
  rw [Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (hR x))]
  rw [Finset.sum_comm]
  unfold CsetU
  rw [Finset.sum_filter, ← Fintype.sum_equiv (snocEq τ (Fin (n + 1 - K)))
    (fun p => if ContCond K n (τ + 1) lam u (Fin.snoc p.1 p.2 : Fin (τ + 1) → Fin (n + 1 - K))
        then H.commChain (Fin.snoc p.1 p.2 : Fin (τ + 1) → Fin (n + 1 - K)) Y else 0) _ (fun p => rfl)]
  rw [Fintype.sum_prod_type, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  have hi := cont_snoc_iff (K := K) (n := n) lam u i
  by_cases hc : ContCond K n τ lam u i
  · rw [if_pos hc]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hc2 : 1 ≤ x.val ∧ (edgeSites K (x.val + 1) ∩ (Finset.Icc 1 lam ∪
          Finset.univ.biUnion (fun r : Fin τ => edgeSites K ((i r).val + 1)))).Nonempty ∧
          x.val + K ≤ u
    · rw [if_pos ((hi x).mpr ⟨hc, hc2⟩), if_pos hc2]
    · rw [if_neg (fun h => hc2 ((hi x).mp h).2), if_neg hc2]
  · rw [if_neg hc]
    apply Finset.sum_eq_zero
    intro x _
    rw [if_neg (fun h => hc ((hi x).mp h).1)]

lemma cont_iter (H : KLocalLine n K) (lam u : ℕ) (hlam : 1 ≤ lam) (hlu : lam ≤ u) (hu : K ≤ u)
    (Y : Op n) (hY : IsSupportedOn Y (prefixSet n lam)) : ∀ τ : ℕ,
    ∑ i ∈ CsetU K n τ lam u, H.commChain i Y =
      (fun Z => (H.hamPrefix u - H.hamFirst) * Z - Z * (H.hamPrefix u - H.hamFirst))^[τ] Y := by
  intro τ
  induction τ with
  | zero =>
    have : CsetU K n 0 lam u = Finset.univ := by
      ext i; simp [CsetU, ContCond]
    rw [this]
    simp [KLocalLine.commChain]
  | succ τ ih =>
    rw [cont_step H lam u hlam hlu hu Y hY τ, ih, Function.iterate_succ_apply']

end cont


section misc

variable {K : ℕ}

lemma cont_split (hK : 2 ≤ K) (τ lam u : ℕ) (hlam : 1 ≤ lam) (hlu : lam ≤ u)
    (F : (Fin τ → Fin (n + 1 - K)) → Op n) :
    ∑ i ∈ CsetU K n τ lam u, F i =
      ∑ ℓ ∈ Finset.Icc lam u, ∑ i ∈ KLocalLine.contSeqs K n τ lam ℓ, F i := by
  rw [← Finset.sum_biUnion]
  · apply Finset.sum_congr _ (fun _ _ => rfl)
    ext i
    simp only [Finset.mem_biUnion, Finset.mem_Icc, CsetU, KLocalLine.contSeqs, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · intro hi
      obtain ⟨c, hc, hlc, hcu⟩ := cont_interval hK lam u hlam τ i hi
      exact ⟨c, ⟨hlc, hcu hlu⟩, hi.1, hi.2.1, hc⟩
    · rintro ⟨ℓ, ⟨_, hℓu⟩, h1, h2, h3⟩
      refine ⟨h1, h2, fun s => ?_⟩
      have hsub : edgeSites K ((i s).val + 1) ⊆ Finset.Icc 1 ℓ := by
        rw [← h3]
        intro v hv
        exact Finset.mem_union_right _
          (Finset.subset_biUnion_of_mem (fun r => edgeSites K ((i r).val + 1))
            (Finset.mem_univ s) hv)
      have hmem : (i s).val + 1 + K - 1 ∈ edgeSites K ((i s).val + 1) := by
        simp only [edgeSites, Finset.mem_Icc]; omega
      have := hsub hmem
      simp only [Finset.mem_Icc] at this
      omega
  · intro ℓ₁ h1 ℓ₂ h2 hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [KLocalLine.contSeqs, Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
    apply hne
    have := hi1.2.2.symm.trans hi2.2.2
    simp only [Finset.coe_Icc, Set.mem_Icc] at h1 h2
    have h3 : ℓ₁ ∈ Finset.Icc 1 ℓ₂ := by rw [← this]; simp; omega
    have h4 : ℓ₂ ∈ Finset.Icc 1 ℓ₁ := by rw [this]; simp; omega
    simp at h3 h4
    omega

/-- the subalgebra of operators supported on `S` -/
def suppSub (S : Set (Fin n)) : Subalgebra ℂ (Op n) where
  carrier := {X | IsSupportedOn X S}
  mul_mem' := fun ha hb => supp_mul ha hb
  one_mem' := supp_one S
  add_mem' := fun ha hb => supp_add ha hb
  zero_mem' := supp_zero S
  algebraMap_mem' := fun c => by
    show IsSupportedOn (algebraMap ℂ (Op n) c) S
    rw [Algebra.algebraMap_eq_smul_one]
    exact supp_smul c (supp_one S)

lemma supp_exp (S : Set (Fin n)) (X : Op n) (hX : IsSupportedOn X S) :
    IsSupportedOn (NormedSpace.exp X) S := by
  have hclosed : IsClosed ((suppSub S : Subalgebra ℂ (Op n)) : Set (Op n)) :=
    (Subalgebra.toSubmodule (suppSub S)).closed_of_finiteDimensional
  exact NormedSpace.exp_mem (R := ℂ) (s := suppSub S) hclosed hX

lemma hamPrefix_supp (H : KLocalLine n K) (m : ℕ) :
    IsSupportedOn (H.hamPrefix m) (prefixSet n m) := by
  unfold KLocalLine.hamPrefix
  apply supp_sum
  intro j hj
  rw [Finset.mem_filter] at hj
  apply supp_mono (H.supported j hj.1)
  intro v hv
  simp only [siteSet, prefixSet, Set.mem_setOf_eq] at hv ⊢
  have := Finset.mem_Icc.mp hj.1
  omega

lemma hamFirst_supp (H : KLocalLine n K) (m : ℕ) (hm : K ≤ m) :
    IsSupportedOn H.hamFirst (prefixSet n m) := by
  unfold KLocalLine.hamFirst
  apply supp_sum
  intro j hj
  rw [Finset.mem_filter] at hj
  apply supp_mono (H.supported j hj.1)
  intro v hv
  simp only [siteSet, prefixSet, Set.mem_setOf_eq, Finset.mem_Icc] at hv hj ⊢
  omega

lemma arakiM_inv_eq (H : KLocalLine n K) (β : ℝ) (m : ℕ) :
    (H.arakiM β m)⁻¹ = NormedSpace.exp (-((-((-β : ℝ) : ℂ)) • (H.hamPrefix m - H.hamFirst))) *
      NormedSpace.exp (-((-(β : ℂ)) • H.hamPrefix m)) := by
  unfold KLocalLine.arakiM expNeg
  rw [Matrix.mul_inv_rev, Matrix.exp_neg, Matrix.exp_neg]

lemma arakiM_inv_supp (H : KLocalLine n K) (β : ℝ) (m : ℕ) (hm : K ≤ m) :
    IsSupportedOn (H.arakiM β m)⁻¹ (prefixSet n m) := by
  rw [arakiM_inv_eq]
  have hA := hamPrefix_supp H m
  have hB := supp_sub hA (hamFirst_supp H m hm)
  have hneg : ∀ X : Op n, IsSupportedOn X (prefixSet n m) → IsSupportedOn (-X) (prefixSet n m) := by
    intro X hX
    have := supp_smul (-1 : ℂ) hX
    rwa [neg_one_smul] at this
  apply supp_mul
  · exact supp_exp _ _ (hneg _ (supp_smul _ hB))
  · exact supp_exp _ _ (hneg _ (supp_smul _ hA))

lemma arakiTerm_supp (H : KLocalLine n K) (t ℓ : ℕ) :
    IsSupportedOn (H.arakiTerm t ℓ) (prefixSet n ℓ) := by
  have hterm : H.arakiTerm t ℓ = ∑ e ∈ growthSeqs K n t ℓ, ((-1 : ℂ) ^ t) • chain H e := rfl
  rw [hterm]
  apply supp_sum
  intro e he
  simp only [growthSeqs, Finset.mem_filter, Finset.mem_univ, true_and] at he
  exact supp_smul _ (chain_supp H e ℓ he.2).1

lemma shellTerm_supp (H : KLocalLine n K) (β : ℝ) (m t ℓ : ℕ) (hm : K ≤ m) (hmℓ : m ≤ ℓ) :
    IsSupportedOn (H.shellTerm β m t ℓ) (prefixSet n ℓ) := by
  unfold KLocalLine.shellTerm
  apply supp_mul _ (arakiTerm_supp H t ℓ)
  apply supp_mono (arakiM_inv_supp H β m hm)
  intro v hv
  simp only [siteSet, prefixSet, Set.mem_setOf_eq] at hv ⊢
  omega

lemma arakiTerm_small (H : KLocalLine n K) (m t ℓ : ℕ) (ht : t < (m + K - 1) / K)
    (hℓ : m < ℓ) : H.arakiTerm t ℓ = 0 := by
  have hK := H.two_le
  have hGS : growthSeqs K n t ℓ = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro e he
    simp only [growthSeqs, Finset.mem_filter, Finset.mem_univ, true_and] at he
    have hcard : (Finset.Icc 1 ℓ).card ≤ t * K := by
      rw [← he.2]
      unfold growthUnion
      calc _ ≤ ∑ s : Fin t, (edgeSites K ((e s).val + 1)).card := Finset.card_biUnion_le
        _ = ∑ _s : Fin t, K := by
            apply Finset.sum_congr rfl; intro s _
            simp only [edgeSites, Nat.card_Icc]; omega
        _ = t * K := by simp
    simp at hcard
    have h1 : (t + 1) * K ≤ m + K - 1 := (Nat.le_div_iff_mul_le (by omega : 0 < K)).mp ht
    have e1 : (t + 1) * K = t * K + K := by ring
    rw [e1] at h1
    generalize t * K = P at h1 hcard
    omega
  have hterm : H.arakiTerm t ℓ = ∑ e ∈ growthSeqs K n t ℓ, ((-1 : ℂ) ^ t) • chain H e := rfl
  rw [hterm, hGS, Finset.sum_empty]

lemma part1 (H : KLocalLine n K) (β : ℝ) (m : ℕ) :
    expNeg (-β) (H.hamPrefix m - H.hamFirst) * (H.arakiM β m)⁻¹ * expNeg β (H.hamPrefix m) = 1 := by
  unfold KLocalLine.arakiM
  have h1 : IsUnit (expNeg β (H.hamPrefix m)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_exp _)
  have h2 : IsUnit (expNeg (-β) (H.hamPrefix m - H.hamFirst)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_exp _)
  rw [Matrix.mul_inv_rev, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ h2, Matrix.one_mul,
    Matrix.nonsing_inv_mul _ h1]

end misc


section norms

variable {K : ℕ}

open scoped Matrix.Norms.Operator in
lemma commChain_norm (H : KLocalLine n K) (h : ℝ) (h0 : 0 ≤ h)
    (hh : ∀ j ∈ Finset.Icc 1 (n + 1 - K), ‖H.term j‖ ≤ h) :
    ∀ (l : List ℕ) (Y : Op n), (∀ j ∈ l, j ∈ Finset.Icc 1 (n + 1 - K)) →
      ‖l.foldl (fun Z j => H.term j * Z - Z * H.term j) Y‖ ≤ (2 * h) ^ l.length * ‖Y‖ := by
  intro l
  induction l with
  | nil => intro Y _; simp
  | cons j l ih =>
    intro Y hl
    rw [List.foldl_cons, List.length_cons, pow_succ]
    have hj := hh j (hl j List.mem_cons_self)
    have h1 : ‖H.term j * Y - Y * H.term j‖ ≤ 2 * h * ‖Y‖ := by
      calc ‖H.term j * Y - Y * H.term j‖ ≤ ‖H.term j * Y‖ + ‖Y * H.term j‖ := norm_sub_le _ _
        _ ≤ ‖H.term j‖ * ‖Y‖ + ‖Y‖ * ‖H.term j‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
        _ ≤ h * ‖Y‖ + ‖Y‖ * h := by
            gcongr
        _ = 2 * h * ‖Y‖ := by ring
    calc _ ≤ (2 * h) ^ l.length * ‖H.term j * Y - Y * H.term j‖ :=
          ih _ (fun j' hj' => hl j' (List.mem_cons_of_mem _ hj'))
      _ ≤ (2 * h) ^ l.length * (2 * h * ‖Y‖) := by gcongr
      _ = (2 * h) ^ l.length * (2 * h) * ‖Y‖ := by ring

open scoped Matrix.Norms.Operator in
lemma chain_norm (H : KLocalLine n K) (h : ℝ) (h0 : 0 ≤ h)
    (hh : ∀ j ∈ Finset.Icc 1 (n + 1 - K), ‖H.term j‖ ≤ h) :
    ∀ (l : List ℕ) (Y : Op n), (∀ j ∈ l, j ∈ Finset.Icc 1 (n + 1 - K)) →
      ‖l.foldl (fun Z j => H.arakiStep j Z) Y‖ ≤ (2 * h) ^ l.length * ‖Y‖ := by
  intro l
  induction l with
  | nil => intro Y _; simp
  | cons j l ih =>
    intro Y hl
    rw [List.foldl_cons, List.length_cons, pow_succ]
    have hj := hh j (hl j List.mem_cons_self)
    have h1 : ‖H.arakiStep j Y‖ ≤ 2 * h * ‖Y‖ := by
      unfold KLocalLine.arakiStep
      split_ifs with hj1
      · subst hj1
        calc ‖H.term 1 * Y‖ ≤ ‖H.term 1‖ * ‖Y‖ := norm_mul_le _ _
          _ ≤ h * ‖Y‖ := by gcongr
          _ ≤ 2 * h * ‖Y‖ := by nlinarith [norm_nonneg Y]
      · calc ‖H.term j * Y - Y * H.term j‖ ≤ ‖H.term j * Y‖ + ‖Y * H.term j‖ := norm_sub_le _ _
          _ ≤ ‖H.term j‖ * ‖Y‖ + ‖Y‖ * ‖H.term j‖ :=
              add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
          _ ≤ h * ‖Y‖ + ‖Y‖ * h := by gcongr
          _ = 2 * h * ‖Y‖ := by ring
    calc _ ≤ (2 * h) ^ l.length * ‖H.arakiStep j Y‖ :=
          ih _ (fun j' hj' => hl j' (List.mem_cons_of_mem _ hj'))
      _ ≤ (2 * h) ^ l.length * (2 * h * ‖Y‖) := by gcongr
      _ = (2 * h) ^ l.length * (2 * h) * ‖Y‖ := by ring

open scoped Matrix.Norms.Operator in
lemma arakiTerm_norm (H : KLocalLine n K) (h : ℝ) (h0 : 0 ≤ h)
    (hh : ∀ j ∈ Finset.Icc 1 (n + 1 - K), ‖H.term j‖ ≤ h) (t ℓ : ℕ) :
    ‖H.arakiTerm t ℓ‖ ≤ ((n + 1 - K : ℕ) : ℝ) ^ t * ((2 * h) ^ t * ‖(1 : Op n)‖) := by
  have hterm : H.arakiTerm t ℓ = ∑ e ∈ growthSeqs K n t ℓ, ((-1 : ℂ) ^ t) • chain H e := rfl
  rw [hterm]
  calc ‖∑ e ∈ growthSeqs K n t ℓ, ((-1 : ℂ) ^ t) • chain H e‖
      ≤ ∑ e ∈ growthSeqs K n t ℓ, ‖((-1 : ℂ) ^ t) • chain H e‖ := norm_sum_le _ _
    _ ≤ ∑ _e ∈ growthSeqs K n t ℓ, (2 * h) ^ t * ‖(1 : Op n)‖ := by
        apply Finset.sum_le_sum
        intro e _
        rw [norm_smul]
        simp only [norm_pow, norm_neg, norm_one, one_pow, one_mul]
        have := chain_norm H h h0 hh (List.ofFn (fun s => (e s).val + 1)) 1 (by
          intro j hj
          rw [List.mem_ofFn] at hj
          obtain ⟨s, rfl⟩ := hj
          simp only [Finset.mem_Icc]; have := (e s).isLt; omega)
        simpa [chain, List.length_ofFn] using this
    _ = (growthSeqs K n t ℓ).card * ((2 * h) ^ t * ‖(1 : Op n)‖) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((n + 1 - K : ℕ) : ℝ) ^ t * ((2 * h) ^ t * ‖(1 : Op n)‖) := by
        gcongr
        have : (growthSeqs K n t ℓ).card ≤ (n + 1 - K) ^ t := by
          calc (growthSeqs K n t ℓ).card ≤ (Finset.univ : Finset (Fin t → Fin (n + 1 - K))).card :=
                Finset.card_le_univ _
            _ = (n + 1 - K) ^ t := by simp
        exact_mod_cast this

end norms


section final

variable {K : ℕ}

open scoped Matrix.Norms.Operator in
lemma shellComm_norm (H : KLocalLine n K) (h : ℝ) (h0 : 0 ≤ h)
    (hh : ∀ j ∈ Finset.Icc 1 (n + 1 - K), ‖H.term j‖ ≤ h) (β : ℝ) (m t τ ℓ : ℕ) :
    ‖H.shellComm β m t τ ℓ‖ ≤ ((ℓ + 1 : ℕ) : ℝ) * ((((n + 1 - K : ℕ) : ℝ) ^ τ * (2 * h) ^ τ) *
      (‖(H.arakiM β m)⁻¹‖ * (((n + 1 - K : ℕ) : ℝ) ^ t * ((2 * h) ^ t * ‖(1 : Op n)‖)))) := by
  unfold KLocalLine.shellComm
  have hS : ∀ lam, ‖H.shellTerm β m t lam‖ ≤
      ‖(H.arakiM β m)⁻¹‖ * (((n + 1 - K : ℕ) : ℝ) ^ t * ((2 * h) ^ t * ‖(1 : Op n)‖)) := by
    intro lam
    unfold KLocalLine.shellTerm
    calc _ ≤ ‖(H.arakiM β m)⁻¹‖ * ‖H.arakiTerm t lam‖ := norm_mul_le _ _
      _ ≤ _ := by gcongr; exact arakiTerm_norm H h h0 hh t lam
  have hC : ∀ lam, ‖∑ i ∈ KLocalLine.contSeqs K n τ lam ℓ, H.commChain i (H.shellTerm β m t lam)‖ ≤
      (((n + 1 - K : ℕ) : ℝ) ^ τ * (2 * h) ^ τ) *
        (‖(H.arakiM β m)⁻¹‖ * (((n + 1 - K : ℕ) : ℝ) ^ t * ((2 * h) ^ t * ‖(1 : Op n)‖))) := by
    intro lam
    calc _ ≤ ∑ i ∈ KLocalLine.contSeqs K n τ lam ℓ, ‖H.commChain i (H.shellTerm β m t lam)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _i ∈ KLocalLine.contSeqs K n τ lam ℓ, (2 * h) ^ τ *
            (‖(H.arakiM β m)⁻¹‖ * (((n + 1 - K : ℕ) : ℝ) ^ t * ((2 * h) ^ t * ‖(1 : Op n)‖))) := by
          apply Finset.sum_le_sum
          intro i _
          have := commChain_norm H h h0 hh (List.ofFn (fun s => (i s).val + 1))
            (H.shellTerm β m t lam) (by
              intro j hj
              rw [List.mem_ofFn] at hj
              obtain ⟨s, rfl⟩ := hj
              simp only [Finset.mem_Icc]; have := (i s).isLt; omega)
          rw [List.length_ofFn] at this
          calc _ ≤ _ := this
            _ ≤ _ := by gcongr; exact hS lam
      _ = (KLocalLine.contSeqs K n τ lam ℓ).card * ((2 * h) ^ τ *
            (‖(H.arakiM β m)⁻¹‖ * (((n + 1 - K : ℕ) : ℝ) ^ t * ((2 * h) ^ t * ‖(1 : Op n)‖)))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((n + 1 - K : ℕ) : ℝ) ^ τ * ((2 * h) ^ τ *
            (‖(H.arakiM β m)⁻¹‖ * (((n + 1 - K : ℕ) : ℝ) ^ t * ((2 * h) ^ t * ‖(1 : Op n)‖)))) := by
          gcongr
          have : (KLocalLine.contSeqs K n τ lam ℓ).card ≤ (n + 1 - K) ^ τ := by
            calc _ ≤ (Finset.univ : Finset (Fin τ → Fin (n + 1 - K))).card := Finset.card_le_univ _
              _ = (n + 1 - K) ^ τ := by simp
          exact_mod_cast this
      _ = _ := by ring
  calc _ ≤ ∑ lam ∈ Finset.Icc (m + 1) ℓ,
        ‖∑ i ∈ KLocalLine.contSeqs K n τ lam ℓ, H.commChain i (H.shellTerm β m t lam)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _lam ∈ Finset.Icc (m + 1) ℓ, (((n + 1 - K : ℕ) : ℝ) ^ τ * (2 * h) ^ τ) *
        (‖(H.arakiM β m)⁻¹‖ * (((n + 1 - K : ℕ) : ℝ) ^ t * ((2 * h) ^ t * ‖(1 : Op n)‖))) :=
        Finset.sum_le_sum (fun lam _ => hC lam)
    _ = (Finset.Icc (m + 1) ℓ).card * ((((n + 1 - K : ℕ) : ℝ) ^ τ * (2 * h) ^ τ) *
        (‖(H.arakiM β m)⁻¹‖ * (((n + 1 - K : ℕ) : ℝ) ^ t * ((2 * h) ^ t * ‖(1 : Op n)‖)))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by
        gcongr
        have : (Finset.Icc (m + 1) ℓ).card ≤ ℓ + 1 := by simp; omega
        exact_mod_cast this

open scoped Matrix.Norms.Operator in
lemma g_summable (H : KLocalLine n K) (β : ℝ) (m ℓ : ℕ) :
    Summable (fun p : ℕ × ℕ => if (m + K - 1) / K ≤ p.1 then
      (β ^ (p.1 + p.2) / ((p.1)! * (p.2)! : ℝ)) • H.shellComm β m p.1 p.2 ℓ else 0) := by
  set h : ℝ := ∑ j ∈ Finset.Icc 1 (n + 1 - K), ‖H.term j‖ with hdef
  have h0 : 0 ≤ h := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hh : ∀ j ∈ Finset.Icc 1 (n + 1 - K), ‖H.term j‖ ≤ h := fun j hj =>
    Finset.single_le_sum (f := fun j => ‖H.term j‖) (fun _ _ => norm_nonneg _) hj
  set N : ℝ := ((n + 1 - K : ℕ) : ℝ) with hN
  set a : ℝ := |β| * (N * (2 * h)) with ha
  set C : ℝ := ((ℓ + 1 : ℕ) : ℝ) * (‖(H.arakiM β m)⁻¹‖ * ‖(1 : Op n)‖) with hCdef
  have hsum : Summable (fun p : ℕ × ℕ => C * ((a ^ p.1 / (p.1)!) * (a ^ p.2 / (p.2)!))) := by
    apply Summable.mul_left
    exact (Real.summable_pow_div_factorial a).mul_of_nonneg (Real.summable_pow_div_factorial a)
      (fun k => by positivity) (fun k => by positivity)
  refine Summable.of_norm_bounded hsum (fun p => ?_)
  split_ifs
  · rw [← algebraMap_smul ℂ, norm_smul]
    have hn := shellComm_norm H h h0 hh β m p.1 p.2 ℓ
    have e1 : ‖(algebraMap ℝ ℂ) (β ^ (p.1 + p.2) / ((p.1)! * (p.2)! : ℝ))‖ =
        |β| ^ (p.1 + p.2) / ((p.1)! * (p.2)! : ℝ) := by
      rw [Complex.coe_algebraMap, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_pow,
        abs_of_pos (by positivity : (0 : ℝ) < (p.1)! * (p.2)!)]
    rw [e1]
    have hN0 : 0 ≤ N := by positivity
    calc |β| ^ (p.1 + p.2) / ((p.1)! * (p.2)! : ℝ) * ‖H.shellComm β m p.1 p.2 ℓ‖
        ≤ |β| ^ (p.1 + p.2) / ((p.1)! * (p.2)! : ℝ) * (((ℓ + 1 : ℕ) : ℝ) * ((N ^ p.2 * (2 * h) ^ p.2) *
            (‖(H.arakiM β m)⁻¹‖ * (N ^ p.1 * ((2 * h) ^ p.1 * ‖(1 : Op n)‖))))) := by
          gcongr
      _ = C * ((a ^ p.1 / (p.1)!) * (a ^ p.2 / (p.2)!)) := by
          rw [hCdef, ha, mul_pow, mul_pow, mul_pow, mul_pow, pow_add]
          field_simp
          ring
  · simp only [norm_zero]
    positivity

lemma iter_zero (B : Op n) (τ : ℕ) : (fun Z => B * Z - Z * B)^[τ] 0 = 0 := by
  induction τ with
  | zero => rfl
  | succ τ ih => rw [Function.iterate_succ_apply', ih]; simp

lemma claim (H : KLocalLine n K) (β : ℝ) (m u : ℕ) (hKm : K ≤ m) (hmu : m ≤ u) (hun : u ≤ n) :
    expNeg (-β) (H.hamPrefix u - H.hamFirst) * (H.arakiM β m)⁻¹ * expNeg β (H.hamPrefix u) =
      1 + ∑ ℓ ∈ Finset.Icc (m + 1) u, H.quasiTerm β m ℓ := by
  have hK := H.two_le
  set B := H.hamPrefix u - H.hamFirst with hB
  set M := H.arakiM β m with hMdef
  have hMu : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det _).mp
    ((Matrix.isUnit_exp _).mul (Matrix.isUnit_exp _))
  -- the truncated Araki expansions
  have ser : ∀ v, K ≤ v → v ≤ n → HasSum (fun t : ℕ => (((β ^ t / (t ! : ℝ)) : ℝ) : ℂ) •
      (if t = 0 then 1 else ∑ ℓ ∈ Finset.range (v + 1), H.arakiTerm t ℓ))
      (expNeg β (H.hamPrefix v) * expNeg (-β) (H.hamPrefix v - H.hamFirst)) := by
    intro v hv1 hv2
    have hS := exp_prod_series' (H.hamPrefix v) (H.hamPrefix v - H.hamFirst) β
    simp only [term_eq] at hS
    have hE : expNeg β (H.hamPrefix v) * expNeg (-β) (H.hamPrefix v - H.hamFirst) =
        NormedSpace.exp ((-(β : ℂ)) • H.hamPrefix v) *
          NormedSpace.exp ((β : ℂ) • (H.hamPrefix v - H.hamFirst)) := by
      unfold expNeg
      congr 3
      push_cast
      ring
    rw [hE]
    have hf : (fun t : ℕ => (((β ^ t / (t ! : ℝ)) : ℝ) : ℂ) •
        (if t = 0 then 1 else ∑ ℓ ∈ Finset.range (v + 1), H.arakiTerm t ℓ)) =
        (fun t : ℕ => (((β ^ t / (t ! : ℝ)) : ℝ) : ℂ) • ∑ k ∈ Finset.range (t + 1),
          ((t.choose k : ℕ) : ℂ) • ((-H.hamPrefix v) ^ k * (H.hamPrefix v - H.hamFirst) ^ (t - k))) := by
      funext t
      by_cases ht : t = 0
      · subst ht; simp
      · rw [if_neg ht, key_u H v hv1 hv2 t (by omega)]
    rw [hf]
    exact hS
  have hdiff : HasSum (fun t : ℕ => (((β ^ t / (t ! : ℝ)) : ℝ) : ℂ) •
      ∑ ℓ ∈ Finset.Icc (m + 1) u, H.arakiTerm t ℓ)
      (expNeg β (H.hamPrefix u) * expNeg (-β) B - M) := by
    have h1 := (ser u (le_trans hKm hmu) hun).sub (ser m hKm (le_trans hmu hun))
    have hfun : (fun t : ℕ => (((β ^ t / (t ! : ℝ)) : ℝ) : ℂ) •
        ∑ ℓ ∈ Finset.Icc (m + 1) u, H.arakiTerm t ℓ) = (fun t : ℕ =>
        (((β ^ t / (t ! : ℝ)) : ℝ) : ℂ) •
          (if t = 0 then 1 else ∑ ℓ ∈ Finset.range (u + 1), H.arakiTerm t ℓ) -
        (((β ^ t / (t ! : ℝ)) : ℝ) : ℂ) •
          (if t = 0 then 1 else ∑ ℓ ∈ Finset.range (m + 1), H.arakiTerm t ℓ)) := by
      funext t
      rw [← smul_sub]
      congr 1
      by_cases ht : t = 0
      · subst ht
        simp only [eq_self_iff_true, if_true, sub_self]
        apply Finset.sum_eq_zero
        intro ℓ hℓ
        simp only [Finset.mem_Icc] at hℓ
        exact arakiTerm_small H m 0 ℓ (Nat.div_pos (by omega) (by omega)) (by omega)
      · rw [if_neg ht, if_neg ht]
        rw [Finset.range_eq_Ico, Finset.range_eq_Ico,
          ← Finset.sum_Ico_consecutive _ (Nat.zero_le (m + 1)) (by omega : m + 1 ≤ u + 1)]
        rw [← Finset.Ico_add_one_right_eq_Icc]
        abel
    rw [hfun]
    exact h1
  have hT4 : HasSum (fun t : ℕ => (((β ^ t / (t ! : ℝ)) : ℝ) : ℂ) •
      ∑ ℓ ∈ Finset.Icc (m + 1) u, H.shellTerm β m t ℓ)
      (M⁻¹ * (expNeg β (H.hamPrefix u) * expNeg (-β) B) - 1) := by
    have h1 := hdiff.mul_left M⁻¹
    have hfun : (fun t : ℕ => (((β ^ t / (t ! : ℝ)) : ℝ) : ℂ) •
        ∑ ℓ ∈ Finset.Icc (m + 1) u, H.shellTerm β m t ℓ) =
        (fun t : ℕ => M⁻¹ * ((((β ^ t / (t ! : ℝ)) : ℝ) : ℂ) •
          ∑ ℓ ∈ Finset.Icc (m + 1) u, H.arakiTerm t ℓ)) := by
      funext t
      rw [mul_smul_comm, Finset.mul_sum]
      rfl
    have hval : M⁻¹ * (expNeg β (H.hamPrefix u) * expNeg (-β) B) - 1 =
        M⁻¹ * (expNeg β (H.hamPrefix u) * expNeg (-β) B - M) := by
      rw [mul_sub, Matrix.nonsing_inv_mul _ hMu]
    rw [hfun, hval]
    exact h1
  set E2 := expNeg (-β) B with hE2def
  have hE2 : E2 = NormedSpace.exp ((β : ℂ) • B) := by
    rw [hE2def]; unfold expNeg; congr 2; push_cast; ring
  set E2i := NormedSpace.exp ((-(β : ℂ)) • B) with hE2i
  have hE2E2i : E2 * E2i = 1 := by
    rw [hE2, hE2i, neg_smul, Matrix.exp_neg]
    exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_exp _))
  have hT5 := (hT4.mul_left E2).mul_right E2i
  have hX : E2 * M⁻¹ * expNeg β (H.hamPrefix u) - 1 =
      E2 * (M⁻¹ * (expNeg β (H.hamPrefix u) * E2) - 1) * E2i := by
    rw [mul_sub, sub_mul, mul_one, hE2E2i]
    congr 1
    simp only [Matrix.mul_assoc, hE2E2i, Matrix.mul_one]
  let f : ℕ × ℕ → Op n := fun p => (((β ^ p.1 / (p.1 ! : ℝ)) : ℝ) : ℂ) •
    (((β ^ p.2 / (p.2 ! : ℝ)) : ℝ) : ℂ) •
      ∑ ℓ ∈ Finset.Icc (m + 1) u, (fun Z => B * Z - Z * B)^[p.2] (H.shellTerm β m p.1 ℓ)
  have hfiber : ∀ t : ℕ, HasSum (fun τ => f (t, τ))
      (E2 * ((((β ^ t / (t ! : ℝ)) : ℝ) : ℂ) • ∑ ℓ ∈ Finset.Icc (m + 1) u, H.shellTerm β m t ℓ) * E2i) := by
    intro t
    have hc : ∀ ℓ, HasSum (fun τ => (((β ^ τ / (τ ! : ℝ)) : ℝ) : ℂ) •
        (fun Z => B * Z - Z * B)^[τ] (H.shellTerm β m t ℓ)) (E2 * H.shellTerm β m t ℓ * E2i) := by
      intro ℓ
      rw [hE2, hE2i]
      exact conj_series B _ β
    have hs := hasSum_sum (s := Finset.Icc (m + 1) u) (fun ℓ _ => hc ℓ)
    have hs2 := hs.const_smul ((((β ^ t / (t ! : ℝ)) : ℝ) : ℂ))
    have hval : E2 * ((((β ^ t / (t ! : ℝ)) : ℝ) : ℂ) • ∑ ℓ ∈ Finset.Icc (m + 1) u,
        H.shellTerm β m t ℓ) * E2i = (((β ^ t / (t ! : ℝ)) : ℝ) : ℂ) •
          ∑ ℓ ∈ Finset.Icc (m + 1) u, E2 * H.shellTerm β m t ℓ * E2i := by
      rw [mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
    have hfun : (fun τ => f (t, τ)) = (fun τ => (((β ^ t / (t ! : ℝ)) : ℝ) : ℂ) •
        ∑ ℓ ∈ Finset.Icc (m + 1) u, (((β ^ τ / (τ ! : ℝ)) : ℝ) : ℂ) •
          (fun Z => B * Z - Z * B)^[τ] (H.shellTerm β m t ℓ)) := by
      funext τ
      simp only [f]
      rw [Finset.smul_sum]
    rw [hval, hfun]
    exact hs2
  have hfg : ∀ p : ℕ × ℕ, f p = ∑ ℓ'' ∈ Finset.Icc (m + 1) u,
      (if (m + K - 1) / K ≤ p.1 then
        (β ^ (p.1 + p.2) / ((p.1)! * (p.2)! : ℝ)) • H.shellComm β m p.1 p.2 ℓ'' else 0) := by
    intro p
    obtain ⟨t, τ⟩ := p
    simp only [f]
    have hreorg : ∑ ℓ ∈ Finset.Icc (m + 1) u, (fun Z => B * Z - Z * B)^[τ] (H.shellTerm β m t ℓ) =
        ∑ ℓ'' ∈ Finset.Icc (m + 1) u, H.shellComm β m t τ ℓ'' := by
      have h1 : ∀ ℓ ∈ Finset.Icc (m + 1) u, (fun Z => B * Z - Z * B)^[τ] (H.shellTerm β m t ℓ) =
          ∑ ℓ'' ∈ Finset.Icc ℓ u, ∑ i ∈ KLocalLine.contSeqs K n τ ℓ ℓ'',
            H.commChain i (H.shellTerm β m t ℓ) := by
        intro ℓ hℓ
        simp only [Finset.mem_Icc] at hℓ
        rw [← cont_iter H ℓ u (by omega) hℓ.2 (le_trans hKm hmu) _
          (shellTerm_supp H β m t ℓ hKm (by omega)) τ]
        exact cont_split hK τ ℓ u (by omega) hℓ.2 _
      rw [Finset.sum_congr rfl h1]
      unfold KLocalLine.shellComm
      apply Finset.sum_comm'
      intro x y
      simp only [Finset.mem_Icc]
      omega
    by_cases ht : (m + K - 1) / K ≤ t
    · rw [hreorg, Finset.smul_sum, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro ℓ'' _
      rw [if_pos ht, smul_smul, ← algebraMap_smul ℂ (β ^ (t + τ) / ((t)! * (τ)! : ℝ))]
      congr 1
      rw [Complex.coe_algebraMap]
      push_cast
      rw [pow_add]
      field_simp
    · have hz : ∀ ℓ ∈ Finset.Icc (m + 1) u, (fun Z => B * Z - Z * B)^[τ] (H.shellTerm β m t ℓ) = 0 := by
        intro ℓ hℓ
        simp only [Finset.mem_Icc] at hℓ
        have : H.shellTerm β m t ℓ = 0 := by
          unfold KLocalLine.shellTerm
          rw [arakiTerm_small H m t ℓ (by omega) (by omega), mul_zero]
        rw [this, iter_zero]
      rw [Finset.sum_congr rfl hz]
      simp only [Finset.sum_const_zero, smul_zero, if_neg ht]
  have hgs : ∀ ℓ'' : ℕ, Summable (fun p : ℕ × ℕ => if (m + K - 1) / K ≤ p.1 then
      (β ^ (p.1 + p.2) / ((p.1)! * (p.2)! : ℝ)) • H.shellComm β m p.1 p.2 ℓ'' else 0) :=
    fun ℓ'' => g_summable H β m ℓ''
  have hfs : Summable f := by
    have : f = fun p => ∑ ℓ'' ∈ Finset.Icc (m + 1) u, (if (m + K - 1) / K ≤ p.1 then
        (β ^ (p.1 + p.2) / ((p.1)! * (p.2)! : ℝ)) • H.shellComm β m p.1 p.2 ℓ'' else 0) := funext hfg
    rw [this]
    exact summable_sum (fun ℓ'' _ => hgs ℓ'')
  have hS := hfs.hasSum.prod_fiberwise hfiber
  have huniq := hS.unique hT5
  have key : E2 * M⁻¹ * expNeg β (H.hamPrefix u) - 1 =
      ∑ ℓ ∈ Finset.Icc (m + 1) u, H.quasiTerm β m ℓ := by
    rw [hX, ← huniq, show (∑' p, f p) = ∑' p, ∑ ℓ'' ∈ Finset.Icc (m + 1) u,
        (if (m + K - 1) / K ≤ p.1 then
          (β ^ (p.1 + p.2) / ((p.1)! * (p.2)! : ℝ)) • H.shellComm β m p.1 p.2 ℓ'' else 0) from
        congrArg tsum (funext hfg), Summable.tsum_finsetSum (fun ℓ'' _ => hgs ℓ'')]
    rfl
  rw [← key]
  abel

end final


section rev

variable {K : ℕ}

/-- the steps of the expansion of `e^{-β(H_{[u]}-H_1)} e^{β H_{[u]}}` -/
def stepR (H : KLocalLine n K) (j : ℕ) (Y : Op n) : Op n :=
  if j = 1 then Y * H.term 1 else -(H.term j * Y - Y * H.term j)

noncomputable def chainR (H : KLocalLine n K) {t : ℕ} (e : Fin t → Fin (n + 1 - K)) : Op n :=
  (List.ofFn (fun s => (e s).val + 1)).foldl (fun Z j => stepR H j Z) 1

lemma chainR_snoc (H : KLocalLine n K) {t : ℕ} (e : Fin t → Fin (n + 1 - K)) (x : Fin (n + 1 - K)) :
    chainR H (Fin.snoc e x : Fin (t + 1) → Fin (n + 1 - K)) = stepR H (x.val + 1) (chainR H e) := by
  unfold chainR
  rw [List.ofFn_succ', List.concat_eq_append, List.foldl_append]
  simp [Fin.snoc_castSucc, Fin.snoc_last]

lemma stepR_sum (H : KLocalLine n K) (j : ℕ) {ι : Type} (s : Finset ι) (f : ι → Op n) :
    stepR H j (∑ i ∈ s, f i) = ∑ i ∈ s, stepR H j (f i) := by
  unfold stepR
  split_ifs
  · rw [Finset.sum_mul]
  · rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]

lemma foldl_boundR (H : KLocalLine n K) (ℓ : ℕ) :
    ∀ (l : List ℕ) (Y : Op n) (c : ℝ),
      (∀ j ∈ l, j ∈ Finset.Icc 1 (n + 1 - K) ∧ j + K - 1 ≤ ℓ) →
      IsSupportedOn Y (prefixSet n ℓ) → opNorm Y ≤ c →
      IsSupportedOn (l.foldl (fun Z j => stepR H j Z) Y) (prefixSet n ℓ) ∧
        opNorm (l.foldl (fun Z j => stepR H j Z) Y) ≤ 2 ^ l.length * c := by
  intro l
  induction l with
  | nil => intro Y c _ hY hc; simpa using ⟨hY, hc⟩
  | cons j l ih =>
    intro Y c hl hY hc
    have hj := hl j (List.mem_cons_self)
    have hHs : IsSupportedOn (H.term j) (prefixSet n ℓ) := by
      apply supp_mono (H.supported j hj.1)
      intro i hi
      simp only [siteSet, prefixSet, Set.mem_setOf_eq] at hi ⊢
      have := Finset.mem_Icc.mp hj.1
      omega
    have hc0 : 0 ≤ c := le_trans (opNorm_nonneg Y) hc
    have hs1 : IsSupportedOn (stepR H j Y) (prefixSet n ℓ) := by
      unfold stepR
      split_ifs with h
      · subst h; exact supp_mul hY hHs
      · have := supp_sub (supp_mul hHs hY) (supp_mul hY hHs)
        have h2 := supp_smul (-1 : ℂ) this
        rwa [neg_one_smul] at h2
    have hs2 : opNorm (stepR H j Y) ≤ 2 * c := by
      unfold stepR
      have hn := H.norm_le j hj.1
      split_ifs with h
      · subst h
        have := opNorm_mul_le Y (H.term 1)
        have : opNorm Y * opNorm (H.term 1) ≤ c := by
          calc opNorm Y * opNorm (H.term 1) ≤ c * 1 :=
                mul_le_mul hc hn (opNorm_nonneg _) hc0
            _ = c := mul_one c
        linarith
      · have hneg : opNorm (-(H.term j * Y - Y * H.term j)) = opNorm (H.term j * Y - Y * H.term j) := by
          unfold opNorm; rw [map_neg, norm_neg]
        rw [hneg]
        have := comm_bound (H.term j) Y hn
        linarith
    have := ih (stepR H j Y) (2 * c) (fun j' hj' => hl j' (List.mem_cons_of_mem _ hj')) hs1 hs2
    rw [List.foldl_cons, List.length_cons, pow_succ]
    refine ⟨this.1, ?_⟩
    calc opNorm (l.foldl (fun Z j => stepR H j Z) (stepR H j Y)) ≤ 2 ^ l.length * (2 * c) :=
          this.2
      _ = 2 ^ l.length * 2 * c := by ring

lemma chainR_supp (H : KLocalLine n K) {t : ℕ} (e : Fin t → Fin (n + 1 - K)) (m : ℕ)
    (hm : growthUnion K (fun r => (e r).val + 1) = Finset.Icc 1 m) :
    IsSupportedOn (chainR H e) (prefixSet n m) ∧ opNorm (chainR H e) ≤ 2 ^ t := by
  have hK : 2 ≤ K := H.two_le
  have := foldl_boundR H m (List.ofFn (fun s => (e s).val + 1)) 1 1 (by
    intro j hj
    rw [List.mem_ofFn] at hj
    obtain ⟨s, rfl⟩ := hj
    refine ⟨?_, ?_⟩
    · simp only [Finset.mem_Icc]; have := (e s).isLt; omega
    · have hsub : edgeSites K ((e s).val + 1) ⊆ Finset.Icc 1 m := by
        rw [← hm]
        exact Finset.subset_biUnion_of_mem (fun r => edgeSites K ((e r).val + 1)) (Finset.mem_univ s)
      have hmem : (e s).val + 1 + K - 1 ∈ edgeSites K ((e s).val + 1) := by
        simp only [edgeSites, Finset.mem_Icc]; omega
      have := hsub hmem
      simp only [Finset.mem_Icc] at this
      omega) (supp_one _) opNorm_one
  simpa [chainR, List.length_ofFn] using this

lemma vanishR (H : KLocalLine n K) {t : ℕ} (e : Fin t → Fin (n + 1 - K)) (x : Fin (n + 1 - K))
    (m : ℕ) (hm : growthUnion K (fun r => (e r).val + 1) = Finset.Icc 1 m) (hm1 : 1 ≤ m)
    (hmeet : ¬ (edgeSites K (x.val + 1) ∩ growthUnion K (fun r => (e r).val + 1)).Nonempty) :
    stepR H (x.val + 1) (chainR H e) = 0 := by
  have hK : 2 ≤ K := H.two_le
  rw [hm] at hmeet
  have hx : m < x.val + 1 := by
    by_contra hc
    push Not at hc
    apply hmeet
    refine ⟨x.val + 1, ?_⟩
    simp only [Finset.mem_inter, edgeSites, Finset.mem_Icc]
    omega
  unfold stepR
  rw [if_neg (by omega)]
  rw [neg_eq_zero, sub_eq_zero]
  apply supp_comm (H.supported (x.val + 1) (by simp only [Finset.mem_Icc]; have := x.isLt; omega))
    (chainR_supp H e m hm).1
  rw [Set.disjoint_left]
  intro i hi1 hi2
  simp only [siteSet, prefixSet, Set.mem_setOf_eq] at hi1 hi2
  omega

lemma W_eq_uR (H : KLocalLine n K) (u : ℕ) (hu : K ≤ u) (Y : Op n) :
    ∑ j ∈ (Finset.Icc 1 (n + 1 - K)).filter (fun j => j + K ≤ u + 1), stepR H j Y =
      -(H.hamPrefix u - H.hamFirst) * Y + Y * H.hamPrefix u := by
  have hK : 2 ≤ K := H.two_le
  have hfirst : (Finset.Icc 1 (n + 1 - K)).filter (fun j => 1 ∈ Finset.Icc j (j + K - 1)) =
      ((Finset.Icc 1 (n + 1 - K)).filter (fun j => j + K ≤ u + 1)).filter (fun j => j = 1) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by omega⟩, by omega⟩
    · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, by omega⟩
  have hstep : ∀ j, stepR H j Y =
      -(H.term j * Y - Y * H.term j) + (if j = 1 then H.term j * Y else 0) := by
    intro j
    unfold stepR
    by_cases h : j = 1
    · subst h; simp
    · simp [h]
  simp only [hstep]
  rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, ← Finset.sum_filter]
  unfold KLocalLine.hamFirst KLocalLine.hamPrefix
  rw [hfirst, ← Finset.sum_mul (s := ((Finset.Icc 1 (n + 1 - K)).filter
    (fun j => j + K ≤ u + 1)).filter (fun j => j = 1))]
  noncomm_ring

lemma M_step_uR (H : KLocalLine n K) (u : ℕ) {t : ℕ} (ht : 1 ≤ t) :
    ∑ e' ∈ VsetU K n (t + 1) u, chainR H e' =
      ∑ j ∈ (Finset.Icc 1 (n + 1 - K)).filter (fun j => j + K ≤ u + 1),
        stepR H j (∑ e ∈ VsetU K n t u, chainR H e) := by
  simp only [stepR_sum]
  rw [Finset.sum_comm]
  have hR : ∀ e ∈ VsetU K n t u,
      ∑ j ∈ (Finset.Icc 1 (n + 1 - K)).filter (fun j => j + K ≤ u + 1), stepR H j (chainR H e) =
      ∑ x : Fin (n + 1 - K), (if ((edgeSites K (x.val + 1) ∩
        growthUnion K (fun r => (e r).val + 1)).Nonempty ∧ x.val + K ≤ u) then
          chainR H (Fin.snoc e x : Fin (t + 1) → Fin (n + 1 - K)) else 0) := by
    intro e he
    rw [sum_filter_fin]
    apply Finset.sum_congr rfl
    intro x _
    simp only [VsetU, Finset.mem_filter, Finset.mem_univ, true_and] at he
    by_cases hxu : x.val + 1 + K ≤ u + 1
    · rw [if_pos hxu]
      by_cases hmeet : (edgeSites K (x.val + 1) ∩ growthUnion K (fun r => (e r).val + 1)).Nonempty
      · rw [if_pos ⟨hmeet, by omega⟩, chainR_snoc]
      · rw [if_neg (fun h => hmeet h.1)]
        obtain ⟨m, hm, _, hm1⟩ := valid_interval H.two_le t e he.1
        exact vanishR H e x m hm hm1 hmeet
    · rw [if_neg hxu, if_neg (fun h => hxu (by omega))]
  rw [Finset.sum_congr rfl hR]
  unfold VsetU
  rw [Finset.sum_filter, ← Fintype.sum_equiv (snocEq t (Fin (n + 1 - K)))
    (fun p => if (IsValidGrowth K (fun r : Fin (t + 1) =>
      ((Fin.snoc p.1 p.2 : Fin (t + 1) → Fin (n + 1 - K)) r).val + 1) ∧
        ∀ s, ((Fin.snoc p.1 p.2 : Fin (t + 1) → Fin (n + 1 - K)) s).val + K ≤ u)
        then chainR H (Fin.snoc p.1 p.2 : Fin (t + 1) → Fin (n + 1 - K)) else 0) _ (fun p => rfl)]
  rw [Fintype.sum_prod_type, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e _
  by_cases hv : IsValidGrowth K (fun r => (e r).val + 1) ∧ ∀ s, (e s).val + K ≤ u
  · rw [if_pos hv]
    apply Finset.sum_congr rfl
    intro x _
    have hi1 := snoc_valid_iff H ht e x
    have hi2 := snoc_bound_iff e x u
    by_cases hc : (edgeSites K (x.val + 1) ∩ growthUnion K (fun r => (e r).val + 1)).Nonempty ∧
        x.val + K ≤ u
    · rw [if_pos ⟨hi1.mpr ⟨hv.1, hc.1⟩, hi2.mpr ⟨hv.2, hc.2⟩⟩, if_pos hc]
    · rw [if_neg (fun h => hc ⟨(hi1.mp h.1).2, (hi2.mp h.2).2⟩), if_neg hc]
  · rw [if_neg hv]
    apply Finset.sum_eq_zero
    intro x _
    have hi1 := snoc_valid_iff H ht e x
    have hi2 := snoc_bound_iff e x u
    rw [if_neg (fun h => hv ⟨(hi1.mp h.1).1, (hi2.mp h.2).1⟩)]

lemma M_base_uR (H : KLocalLine n K) (u : ℕ) :
    ∑ e ∈ VsetU K n 1 u, chainR H e =
      ∑ j ∈ (Finset.Icc 1 (n + 1 - K)).filter (fun j => j + K ≤ u + 1), stepR H j 1 := by
  have hK := H.two_le
  rw [sum_filter_fin]
  unfold VsetU
  rw [Finset.sum_filter, ← Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin (n + 1 - K))).symm
    (fun x => if (IsValidGrowth K (fun _ : Fin 1 => x.val + 1) ∧ ∀ _s : Fin 1, x.val + K ≤ u)
      then chainR H (fun _ : Fin 1 => x) else 0) _ (fun x => rfl)]
  apply Finset.sum_congr rfl
  intro x _
  rw [valid_one K hK x]
  have hc : chainR H (fun _ : Fin 1 => x) = stepR H (x.val + 1) 1 := by
    simp [chainR]
  rw [hc]
  by_cases hx : x.val = 0
  · by_cases hu : x.val + K ≤ u
    · rw [if_pos ⟨hx, fun _ => hu⟩, if_pos (by omega)]
    · rw [if_neg (fun h => hu (h.2 0)), if_neg (by omega)]
  · rw [if_neg (fun h => hx h.1)]
    have : stepR H (x.val + 1) 1 = 0 := by
      unfold stepR
      rw [if_neg (by omega)]
      simp
    rw [this]
    split_ifs <;> rfl

lemma M_iter_uR (H : KLocalLine n K) (u : ℕ) : ∀ t : ℕ, 1 ≤ t →
    ∑ e ∈ VsetU K n t u, chainR H e =
      (fun Z => ∑ j ∈ (Finset.Icc 1 (n + 1 - K)).filter (fun j => j + K ≤ u + 1),
        stepR H j Z)^[t] 1 := by
  intro t ht
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases h0 : t = 0
    · subst h0
      rw [M_base_uR]
      rfl
    · rw [M_step_uR H u (by omega), ih (by omega), Function.iterate_succ_apply']

lemma binomR (B A Y : Op n) (t : ℕ) :
    (fun Z => -B * Z + Z * A)^[t] Y =
      ∑ k ∈ Finset.range (t + 1), ((t.choose k : ℕ) : ℂ) • ((-B) ^ k * Y * A ^ (t - k)) := by
  set x : Module.End ℂ (Op n) := LinearMap.mulLeft ℂ (-B) with hx
  set y : Module.End ℂ (Op n) := LinearMap.mulRight ℂ A with hy
  have hcomm : Commute x y := LinearMap.commute_mulLeft_right (-B) A
  have hxy : ∀ Z, (x + y) Z = -B * Z + Z * A := by
    intro Z
    simp [hx, hy]
  have hit : ∀ m : ℕ, ((x + y) ^ m) Y = (fun Z => -B * Z + Z * A)^[m] Y := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', Module.End.mul_apply, ih, hxy, Function.iterate_succ_apply']
  rw [← hit, hcomm.add_pow, LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [Module.End.mul_apply, Module.End.mul_apply]
  rw [show ((t.choose k : ℕ) : Module.End ℂ (Op n)) = ((t.choose k : ℕ) : ℂ) • (1 : Module.End ℂ (Op n)) by
    rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul, mul_one]]
  simp only [LinearMap.smul_apply, Module.End.one_apply, map_smul, hx, hy,
    LinearMap.pow_mulLeft, LinearMap.pow_mulRight, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
  rw [mul_assoc]

/-- the terms of the reverse expansion -/
noncomputable def termR (H : KLocalLine n K) (t ℓ : ℕ) : Op n :=
  ∑ e ∈ growthSeqs K n t ℓ, chainR H e

lemma key_uR (H : KLocalLine n K) (u : ℕ) (hKu : K ≤ u) (hun : u ≤ n) (t : ℕ) (ht : 1 ≤ t) :
    ∑ ℓ ∈ Finset.range (u + 1), termR H t ℓ =
      ∑ k ∈ Finset.range (t + 1), ((t.choose k : ℕ) : ℂ) •
        ((-(H.hamPrefix u - H.hamFirst)) ^ k * (H.hamPrefix u) ^ (t - k)) := by
  unfold termR
  rw [sum_GS_u H.two_le t u hun (fun e => chainR H e), M_iter_uR H u t ht]
  have hW : (fun Z => ∑ j ∈ (Finset.Icc 1 (n + 1 - K)).filter (fun j => j + K ≤ u + 1),
      stepR H j Z) = (fun Z => -(H.hamPrefix u - H.hamFirst) * Z + Z * H.hamPrefix u) :=
    funext (fun Z => W_eq_uR H u hKu Z)
  rw [hW, binomR]
  simp only [mul_one]

lemma termR_norm (H : KLocalLine n K) (t ℓ : ℕ) :
    opNorm (termR H t ℓ) ≤ 2 ^ t * (growthCount K n t ℓ : ℝ) := by
  unfold termR
  calc opNorm (∑ e ∈ growthSeqs K n t ℓ, chainR H e)
      ≤ ∑ e ∈ growthSeqs K n t ℓ, opNorm (chainR H e) := opNorm_sum_le _ _
    _ ≤ ∑ _e ∈ growthSeqs K n t ℓ, (2 : ℝ) ^ t := by
        apply Finset.sum_le_sum
        intro e he
        simp only [growthSeqs, Finset.mem_filter, Finset.mem_univ, true_and] at he
        exact (chainR_supp H e ℓ he.2).2
    _ = 2 ^ t * (growthCount K n t ℓ : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, growthCount]; ring

lemma arakiTerm_norm' (H : KLocalLine n K) (t ℓ : ℕ) :
    opNorm (H.arakiTerm t ℓ) ≤ 2 ^ t * (growthCount K n t ℓ : ℝ) := by
  have hterm : H.arakiTerm t ℓ = ∑ e ∈ growthSeqs K n t ℓ, ((-1 : ℂ) ^ t) • chain H e := rfl
  rw [hterm]
  calc opNorm (∑ e ∈ growthSeqs K n t ℓ, ((-1 : ℂ) ^ t) • chain H e)
      ≤ ∑ e ∈ growthSeqs K n t ℓ, opNorm (((-1 : ℂ) ^ t) • chain H e) := opNorm_sum_le _ _
    _ ≤ ∑ _e ∈ growthSeqs K n t ℓ, (2 : ℝ) ^ t := by
        apply Finset.sum_le_sum
        intro e he
        simp only [growthSeqs, Finset.mem_filter, Finset.mem_univ, true_and] at he
        have : opNorm (((-1 : ℂ) ^ t) • chain H e) = opNorm (chain H e) := by
          unfold opNorm; rw [map_smul, norm_smul]; simp
        rw [this]
        exact (chain_supp H e ℓ he.2).2
    _ = 2 ^ t * (growthCount K n t ℓ : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, growthCount]; ring

end rev


section bounds

variable {K : ℕ}

lemma theta2_le : Real.exp (1 / Real.log 2) * Real.log (2 + 1 / 2) /
    (Real.log 2 - Real.log (Real.log 2)) ≤ 4.4 := by
  have hl2 := Real.log_two_gt_d9
  have hl2' : 0 < Real.log 2 := by linarith
  have hden : 1 ≤ Real.log 2 - Real.log (Real.log 2) := by
    have := Real.log_le_sub_one_of_pos hl2'
    linarith
  have hnum : Real.log (2 + 1 / 2) ≤ 1 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have := Real.exp_one_gt_d9
    linarith
  have hnum0 : 0 ≤ Real.log (2 + 1 / 2) := Real.log_nonneg (by norm_num)
  have hinv : 1 / Real.log 2 ≤ 1.45 := by
    rw [div_le_iff₀ hl2']
    linarith
  have hexp : Real.exp (1 / Real.log 2) ≤ 4.4 := by
    have h1 : Real.exp (1 / Real.log 2) ≤ Real.exp 1.45 := Real.exp_le_exp.mpr hinv
    have h2 : Real.exp 1.45 = Real.exp 1 * Real.exp 0.45 := by
      rw [← Real.exp_add]; norm_num
    have h3 := Real.exp_one_lt_d9
    have h4 : Real.exp 0.45 ≤ 1.57 := by
      have hb := Real.exp_bound (x := 0.45) (by norm_num [abs_of_pos]) (n := 4) (by norm_num)
      have hb2 := le_of_abs_le hb |> fun _ => (abs_le.mp hb).2
      norm_num [Finset.sum_range_succ, Nat.factorial, abs_of_pos] at hb2
      linarith
    have h5 : 0 < Real.exp 0.45 := Real.exp_pos _
    nlinarith
  calc Real.exp (1 / Real.log 2) * Real.log (2 + 1 / 2) / (Real.log 2 - Real.log (Real.log 2))
      ≤ Real.exp (1 / Real.log 2) * Real.log (2 + 1 / 2) / 1 := by
        apply div_le_div_of_nonneg_left _ zero_lt_one hden
        exact mul_nonneg (Real.exp_pos _).le hnum0
    _ ≤ 4.4 * 1 / 1 := by
        gcongr
    _ = 4.4 := by norm_num

lemma numeric (hK : 2 ≤ K) (β : ℝ) (hβ : 1 / 2 ≤ β) (N : ℕ → ℝ) (hN0 : ∀ t, 0 ≤ N t)
    (hN1 : N 1 ≤ 1)
    (hN : ∀ t : ℕ, 2 ≤ t → N t ≤ (t ! : ℝ) * ((Real.exp (1 / Real.log 2) * Real.log (2 + 1 / 2) /
      (Real.log 2 - Real.log (Real.log 2))) * ((K : ℝ) - 1) / Real.log ((t : ℝ) + 1 / 2)) ^ t)
    (hsum : Summable (fun t : ℕ => β ^ t / (t ! : ℝ) * (if t = 0 then 1 else 2 ^ t * N t))) :
    ∑' t : ℕ, β ^ t / (t ! : ℝ) * (if t = 0 then 1 else 2 ^ t * N t) ≤
      Real.exp (Real.exp (9 * β * K)) := by
  set Θ := Real.exp (1 / Real.log 2) * Real.log (2 + 1 / 2) /
    (Real.log 2 - Real.log (Real.log 2)) with hΘ
  have hΘle : Θ ≤ 4.4 := theta2_le
  have hKr : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hβ0 : 0 < β := by linarith
  have hΘ0 : 0 ≤ Θ := by
    have hl2 := Real.log_two_gt_d9
    have hden : 0 < Real.log 2 - Real.log (Real.log 2) := by
      have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < Real.log 2)
      linarith
    have : 0 ≤ Real.log (2 + 1 / 2) := Real.log_nonneg (by norm_num)
    positivity
  set Δ : ℝ := 8.8 * β * ((K : ℝ) - 1) with hΔ
  have hΔ3 : 3 ≤ Δ := by nlinarith
  -- bound for each term
  have hterm : ∀ t : ℕ, 2 ≤ t → β ^ t / (t ! : ℝ) * (2 ^ t * N t) ≤ (Δ / Real.log t) ^ t := by
    intro t ht
    have htr : (2 : ℝ) ≤ t := by exact_mod_cast ht
    have hlt : 0 < Real.log t := Real.log_pos (by linarith)
    have hlt2 : Real.log t ≤ Real.log ((t : ℝ) + 1 / 2) := Real.log_le_log (by linarith) (by linarith)
    have hfac : (0 : ℝ) < (t ! : ℝ) := by exact_mod_cast Nat.factorial_pos t
    have h1 := hN t ht
    calc β ^ t / (t ! : ℝ) * (2 ^ t * N t)
        ≤ β ^ t / (t ! : ℝ) * (2 ^ t * ((t ! : ℝ) * (Θ * ((K : ℝ) - 1) /
            Real.log ((t : ℝ) + 1 / 2)) ^ t)) := by gcongr
      _ = (2 * β) ^ t * (Θ * ((K : ℝ) - 1) / Real.log ((t : ℝ) + 1 / 2)) ^ t := by
          rw [mul_pow]
          field_simp
      _ = (2 * β * (Θ * ((K : ℝ) - 1)) / Real.log ((t : ℝ) + 1 / 2)) ^ t := by
          rw [← mul_pow]
          congr 1
          ring
      _ ≤ (Δ / Real.log t) ^ t := by
          have hK1 : (0 : ℝ) ≤ (K : ℝ) - 1 := by linarith
          apply pow_le_pow_left₀ (div_nonneg (mul_nonneg (by positivity) (mul_nonneg hΘ0 hK1))
            (by linarith))
          rw [hΔ]
          apply div_le_div₀ (by positivity) _ hlt hlt2
          nlinarith
  -- the supremum bound from Lemma 8.3
  have h83 := (ThermalMPSChain.lemma_8_3 Δ hΔ3).1
  obtain ⟨t₀, ht₀, hmax⟩ := h83.1
  have hsup : ∀ t : ℕ, 2 ≤ t → (Δ / Real.log t) ^ t ≤ Real.exp (Real.exp Δ) := by
    intro t ht
    exact le_trans (hmax t ht) (h83.2 t₀ ht₀ hmax).2
  -- the tail bound
  have htail : ∀ t : ℕ, 2 ≤ t → Real.exp (2 * Δ) < t → (Δ / Real.log t) ^ t ≤ (1 / 2) ^ t := by
    intro t ht hlarge
    have htr : (2 : ℝ) ≤ t := by exact_mod_cast ht
    have hlt : 2 * Δ < Real.log t := by
      rw [Real.lt_log_iff_exp_lt (by linarith)]; exact hlarge
    apply pow_le_pow_left₀ (by positivity)
    rw [div_le_iff₀ (by linarith)]
    linarith
  -- partial sums
  apply Real.tsum_le_of_sum_range_le
  · intro t
    split_ifs
    · positivity
    · exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (hN0 t))
  intro T
  have hle : ∀ t ∈ Finset.range T, β ^ t / (t ! : ℝ) * (if t = 0 then 1 else 2 ^ t * N t) ≤
      (if t = 0 then 1 else if t = 1 then 2 * β else
        (if (t : ℝ) ≤ Real.exp (2 * Δ) then Real.exp (Real.exp Δ) else (1 / 2) ^ t)) := by
    intro t _
    by_cases h0 : t = 0
    · subst h0; simp
    · rw [if_neg h0, if_neg h0]
      by_cases h1 : t = 1
      · subst h1
        rw [if_pos rfl]
        simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one]
        nlinarith [hN0 1]
      · rw [if_neg h1]
        have ht2 : 2 ≤ t := by omega
        have := hterm t ht2
        split_ifs with hs
        · exact le_trans this (hsup t ht2)
        · exact le_trans this (htail t ht2 (by push Not at hs; exact hs))
  calc ∑ t ∈ Finset.range T, β ^ t / (t ! : ℝ) * (if t = 0 then 1 else 2 ^ t * N t)
      ≤ ∑ t ∈ Finset.range T, (if t = 0 then 1 else if t = 1 then 2 * β else
          (if (t : ℝ) ≤ Real.exp (2 * Δ) then Real.exp (Real.exp Δ) else (1 / 2) ^ t)) :=
        Finset.sum_le_sum hle
    _ ≤ ∑ t ∈ Finset.range T, ((if t = 0 then 1 else 0) + (if t = 1 then 2 * β else 0) +
          (if (t : ℝ) ≤ Real.exp (2 * Δ) then Real.exp (Real.exp Δ) else 0) + (1 / 2) ^ t) := by
        apply Finset.sum_le_sum
        intro t _
        have hp : (0 : ℝ) ≤ (1 / 2) ^ t := by positivity
        have he : (0 : ℝ) ≤ Real.exp (Real.exp Δ) := (Real.exp_pos _).le
        split_ifs <;> linarith
    _ = (∑ t ∈ Finset.range T, (if t = 0 then (1 : ℝ) else 0)) +
          (∑ t ∈ Finset.range T, (if t = 1 then 2 * β else 0)) +
          (∑ t ∈ Finset.range T, (if (t : ℝ) ≤ Real.exp (2 * Δ) then Real.exp (Real.exp Δ) else 0)) +
          ∑ t ∈ Finset.range T, (1 / 2 : ℝ) ^ t := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    _ ≤ 1 + 2 * β + (Real.exp (2 * Δ) + 1) * Real.exp (Real.exp Δ) + 2 := by
        have e1 : (∑ t ∈ Finset.range T, (if t = 0 then (1 : ℝ) else 0)) ≤ 1 := by
          rw [Finset.sum_ite_eq']; split_ifs <;> norm_num
        have e2 : (∑ t ∈ Finset.range T, (if t = 1 then 2 * β else 0)) ≤ 2 * β := by
          rw [Finset.sum_ite_eq']; split_ifs <;> linarith
        have e3 : (∑ t ∈ Finset.range T, (if (t : ℝ) ≤ Real.exp (2 * Δ) then
            Real.exp (Real.exp Δ) else 0)) ≤ (Real.exp (2 * Δ) + 1) * Real.exp (Real.exp Δ) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          gcongr
          have hsub : (Finset.range T).filter (fun t : ℕ => (t : ℝ) ≤ Real.exp (2 * Δ)) ⊆
              Finset.range (⌊Real.exp (2 * Δ)⌋₊ + 1) := by
            intro t ht
            rw [Finset.mem_filter] at ht
            rw [Finset.mem_range]
            have := Nat.le_floor ht.2
            omega
          calc (((Finset.range T).filter (fun t : ℕ => (t : ℝ) ≤ Real.exp (2 * Δ))).card : ℝ)
              ≤ ((Finset.range (⌊Real.exp (2 * Δ)⌋₊ + 1)).card : ℝ) := by
                exact_mod_cast Finset.card_le_card hsub
            _ = (⌊Real.exp (2 * Δ)⌋₊ : ℝ) + 1 := by simp
            _ ≤ Real.exp (2 * Δ) + 1 := by
                gcongr; exact Nat.floor_le (Real.exp_pos _).le
        have e4 : ∑ t ∈ Finset.range T, (1 / 2 : ℝ) ^ t ≤ 2 := by
          have := sum_geometric_two_le T
          simpa using this
        linarith
    _ ≤ Real.exp (Real.exp (9 * β * K)) := by
        set a := β * K with ha
        have ha1 : 1 ≤ a := by nlinarith
        have hΔa : Δ ≤ 9 * β * K - 4.6 := by nlinarith
        have hΔa2 : 4.4 * a ≤ Δ := by nlinarith
        have hE : 5 * Real.exp Δ ≤ Real.exp (9 * β * K) := by
          have : Real.exp (9 * β * K) = Real.exp Δ * Real.exp (9 * β * K - Δ) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [this]
          have h46 : 5 ≤ Real.exp (9 * β * K - Δ) := by
            have := Real.add_one_le_exp (9 * β * K - Δ)
            linarith
          nlinarith [Real.exp_pos Δ]
        have hEΔ : 1 + Δ ≤ Real.exp Δ := by linarith [Real.add_one_le_exp Δ]
        have hkey : Real.exp Δ + 2 * Δ + 2 ≤ Real.exp (9 * β * K) := by nlinarith
        have h2Δ : 1 + 2 * Δ ≤ Real.exp (2 * Δ) := by linarith [Real.add_one_le_exp (2 * Δ)]
        have hEE : 1 ≤ Real.exp (Real.exp Δ) := Real.one_le_exp (Real.exp_pos _).le
        have hfinal : Real.exp (Real.exp Δ + 2 * Δ + 2) =
            Real.exp 2 * (Real.exp (2 * Δ) * Real.exp (Real.exp Δ)) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        have he2 : 3 ≤ Real.exp 2 := by
          have := Real.add_one_le_exp (2 : ℝ)
          linarith
        have hmono : Real.exp (Real.exp Δ + 2 * Δ + 2) ≤ Real.exp (Real.exp (9 * β * K)) :=
          Real.exp_le_exp.mpr hkey
        have hP : 0 ≤ Real.exp (2 * Δ) * Real.exp (Real.exp Δ) := by positivity
        have h3a : 3 + 2 * β ≤ Real.exp (2 * Δ) * Real.exp (Real.exp Δ) := by
          have : 3 + 2 * β ≤ Real.exp (2 * Δ) := by nlinarith
          nlinarith
        nlinarith

end bounds


section mnorm

variable {K : ℕ}

lemma count_one_K (hK : 2 ≤ K) (ℓ : ℕ) : growthCount K n 1 ℓ ≤ if ℓ = K then 1 else 0 := by
  unfold growthCount
  have hsub : growthSeqs K n 1 ℓ ⊆ Finset.univ.filter
      (fun e : Fin 1 → Fin (n + 1 - K) => (e 0).val = 0 ∧ ℓ = K) := by
    intro e he
    simp only [growthSeqs, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    have h0 := he.1.2.1 0 rfl
    simp only [edgeSites, Finset.mem_Icc] at h0
    have he0 : (e 0).val = 0 := by omega
    refine ⟨he0, ?_⟩
    have hU := he.2
    have : growthUnion K (fun s => (e s).val + 1) = Finset.Icc 1 K := by
      ext v
      simp only [growthUnion, Finset.mem_biUnion, Finset.mem_univ, true_and, edgeSites,
        Finset.mem_Icc]
      constructor
      · rintro ⟨r, hr⟩
        have : r = 0 := Fin.ext (by have := r.isLt; simp)
        subst this
        omega
      · intro hv
        exact ⟨0, by omega⟩
    rw [this] at hU
    have h1 : ℓ ∈ Finset.Icc 1 K ∨ ℓ = 0 := by
      by_cases hl : ℓ = 0
      · right; exact hl
      · left; rw [hU]; simp; omega
    rcases h1 with h1 | h1
    · have h2 : K ∈ Finset.Icc 1 ℓ := by rw [← hU]; simp; omega
      simp at h1 h2; omega
    · subst h1
      have : (1 : ℕ) ∈ Finset.Icc 1 K := by simp; omega
      rw [hU] at this; simp at this
  have hcard : (Finset.univ.filter
      (fun e : Fin 1 → Fin (n + 1 - K) => (e 0).val = 0 ∧ ℓ = K)).card ≤ if ℓ = K then 1 else 0 := by
    split_ifs with hl
    · apply Finset.card_le_one.mpr
      intro a ha b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      funext s
      have : s = 0 := Fin.ext (by have := s.isLt; simp)
      subst this
      exact Fin.ext (by omega)
    · simp [hl]
  exact le_trans (Finset.card_le_card hsub) hcard

lemma count_le_pow (t ℓ : ℕ) : (growthCount K n t ℓ : ℝ) ≤ ((n + 1 - K : ℕ) : ℝ) ^ t := by
  have : growthCount K n t ℓ ≤ (n + 1 - K) ^ t := by
    unfold growthCount
    calc (growthSeqs K n t ℓ).card ≤ (Finset.univ : Finset (Fin t → Fin (n + 1 - K))).card :=
          Finset.card_le_univ _
      _ = (n + 1 - K) ^ t := by simp
  exact_mod_cast this

lemma opNorm_hasSum_le (f : ℕ → Op n) (M : Op n) (hM : HasSum f M) (g : ℕ → ℝ) (hg : Summable g)
    (hfg : ∀ t, opNorm (f t) ≤ g t) : opNorm M ≤ ∑' t, g t := by
  let Φm : Op n →ₗ[ℂ] (EuclideanSpace ℂ (Config n) →L[ℂ] EuclideanSpace ℂ (Config n)) :=
    { toFun := fun X => Matrix.toEuclideanCLM (n := Config n) (𝕜 := ℂ) X
      map_add' := fun X Y => map_add _ X Y
      map_smul' := fun c X => map_smul _ c X }
  have hcont : Continuous Φm := LinearMap.continuous_of_finiteDimensional Φm
  have h2 := hM.map Φm hcont
  exact h2.norm_le_of_bounded hg.hasSum hfg

/-- the series of a truncated Araki expansional, with norm bound -/
lemma araki_norm_bound (hK : 2 ≤ K) (β : ℝ) (hβ : 1 / 2 ≤ β) (u : ℕ) (hun : u ≤ n)
    (X : Op n) (E : ℕ → ℕ → Op n)
    (hX : HasSum (fun t : ℕ => (((β ^ t / (t ! : ℝ)) : ℝ) : ℂ) •
      (if t = 0 then 1 else ∑ ℓ ∈ Finset.range (u + 1), E t ℓ)) X)
    (hE : ∀ t ℓ, opNorm (E t ℓ) ≤ 2 ^ t * (growthCount K n t ℓ : ℝ)) :
    opNorm X ≤ Real.exp (Real.exp (9 * β * K)) := by
  have hβ0 : 0 < β := by linarith
  set N : ℕ → ℝ := fun t => ∑ ℓ ∈ Finset.range (u + 1), (growthCount K n t ℓ : ℝ) with hNdef
  have hN0 : ∀ t, 0 ≤ N t := fun t => Finset.sum_nonneg (fun _ _ => by positivity)
  set g : ℕ → ℝ := fun t => β ^ t / (t ! : ℝ) * (if t = 0 then 1 else 2 ^ t * N t) with hg
  have hfg : ∀ t, opNorm ((((β ^ t / (t ! : ℝ)) : ℝ) : ℂ) •
      (if t = 0 then 1 else ∑ ℓ ∈ Finset.range (u + 1), E t ℓ)) ≤ g t := by
    intro t
    have hs : opNorm ((((β ^ t / (t ! : ℝ)) : ℝ) : ℂ) •
        (if t = 0 then 1 else ∑ ℓ ∈ Finset.range (u + 1), E t ℓ)) =
        β ^ t / (t ! : ℝ) * opNorm (if t = 0 then 1 else ∑ ℓ ∈ Finset.range (u + 1), E t ℓ) := by
      unfold opNorm
      rw [map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rw [hs, hg]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    split_ifs with h0
    · exact opNorm_one
    · calc opNorm (∑ ℓ ∈ Finset.range (u + 1), E t ℓ) ≤ ∑ ℓ ∈ Finset.range (u + 1), opNorm (E t ℓ) :=
            opNorm_sum_le _ _
        _ ≤ ∑ ℓ ∈ Finset.range (u + 1), 2 ^ t * (growthCount K n t ℓ : ℝ) :=
            Finset.sum_le_sum (fun ℓ _ => hE t ℓ)
        _ = 2 ^ t * N t := by rw [hNdef, Finset.mul_sum]
  have hsum : Summable g := by
    set c : ℝ := ((u + 1 : ℕ) : ℝ) with hc
    refine Summable.of_nonneg_of_le (fun t => ?_) (fun t => ?_)
      ((Real.summable_pow_div_factorial (2 * β * ((n + 1 - K : ℕ) : ℝ))).mul_left c)
    · simp only [hg]; split_ifs
      · positivity
      · exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (hN0 t))
    · simp only [hg]
      have hNt : N t ≤ c * ((n + 1 - K : ℕ) : ℝ) ^ t := by
        calc N t ≤ ∑ _ℓ ∈ Finset.range (u + 1), ((n + 1 - K : ℕ) : ℝ) ^ t :=
              Finset.sum_le_sum (fun ℓ _ => count_le_pow t ℓ)
          _ = c * ((n + 1 - K : ℕ) : ℝ) ^ t := by
              rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range]
      have hc1 : (1 : ℝ) ≤ c := by rw [hc]; norm_cast; omega
      split_ifs with h0
      · subst h0; simp; linarith
      · rw [mul_pow, mul_pow]
        have : β ^ t / (t ! : ℝ) * (2 ^ t * N t) ≤ β ^ t / (t ! : ℝ) * (2 ^ t * (c * ((n + 1 - K : ℕ) : ℝ) ^ t)) := by
          gcongr
        calc _ ≤ _ := this
          _ = c * (2 ^ t * β ^ t * ((n + 1 - K : ℕ) : ℝ) ^ t / (t ! : ℝ)) := by ring
  have hN1 : N 1 ≤ 1 := by
    rw [hNdef]
    calc ∑ ℓ ∈ Finset.range (u + 1), (growthCount K n 1 ℓ : ℝ)
        ≤ ∑ ℓ ∈ Finset.range (u + 1), (if ℓ = K then (1 : ℝ) else 0) := by
          apply Finset.sum_le_sum
          intro ℓ _
          have := count_one_K (n := n) hK ℓ
          by_cases hl : ℓ = K
          · rw [if_pos hl] at this ⊢; exact_mod_cast this
          · rw [if_neg hl] at this ⊢
            have h0 : growthCount K n 1 ℓ = 0 := by omega
            simp [h0]
      _ ≤ 1 := by rw [Finset.sum_ite_eq']; split_ifs <;> norm_num
  have hN : ∀ t : ℕ, 2 ≤ t → N t ≤ (t ! : ℝ) * ((Real.exp (1 / Real.log 2) * Real.log (2 + 1 / 2) /
      (Real.log 2 - Real.log (Real.log 2))) * ((K : ℝ) - 1) / Real.log ((t : ℝ) + 1 / 2)) ^ t := by
    intro t ht
    have h73 := ThermalMPSChain.theorem_7_3 n K hK 1 2 (le_refl _) (le_refl _) t (by
      simp; exact_mod_cast ht)
    simp only [one_pow, one_mul, div_one] at h73
    calc N t ≤ ∑ ℓ ∈ Finset.range (n + 1), (growthCount K n t ℓ : ℝ) := by
          rw [hNdef]
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro ℓ hℓ; simp at hℓ ⊢; omega
          · intro _ _ _; positivity
      _ ≤ _ := h73
  calc opNorm X ≤ ∑' t, g t := opNorm_hasSum_le _ X hX g hsum hfg
    _ ≤ Real.exp (Real.exp (9 * β * K)) := numeric hK β hβ N hN0 hN1 hN hsum

end mnorm


section final84

variable {K : ℕ}

lemma serA (H : KLocalLine n K) (β : ℝ) (v : ℕ) (hv1 : K ≤ v) (hv2 : v ≤ n) :
    HasSum (fun t : ℕ => (((β ^ t / (t ! : ℝ)) : ℝ) : ℂ) •
      (if t = 0 then 1 else ∑ ℓ ∈ Finset.range (v + 1), H.arakiTerm t ℓ))
      (expNeg β (H.hamPrefix v) * expNeg (-β) (H.hamPrefix v - H.hamFirst)) := by
  have hS := exp_prod_series' (H.hamPrefix v) (H.hamPrefix v - H.hamFirst) β
  simp only [term_eq] at hS
  have hE : expNeg β (H.hamPrefix v) * expNeg (-β) (H.hamPrefix v - H.hamFirst) =
      NormedSpace.exp ((-(β : ℂ)) • H.hamPrefix v) *
        NormedSpace.exp ((β : ℂ) • (H.hamPrefix v - H.hamFirst)) := by
    unfold expNeg
    congr 3
    push_cast
    ring
  rw [hE]
  have hf : (fun t : ℕ => (((β ^ t / (t ! : ℝ)) : ℝ) : ℂ) •
      (if t = 0 then 1 else ∑ ℓ ∈ Finset.range (v + 1), H.arakiTerm t ℓ)) =
      (fun t : ℕ => (((β ^ t / (t ! : ℝ)) : ℝ) : ℂ) • ∑ k ∈ Finset.range (t + 1),
        ((t.choose k : ℕ) : ℂ) • ((-H.hamPrefix v) ^ k * (H.hamPrefix v - H.hamFirst) ^ (t - k))) := by
    funext t
    by_cases ht : t = 0
    · subst ht; simp
    · rw [if_neg ht, key_u H v hv1 hv2 t (by omega)]
  rw [hf]
  exact hS

lemma serR (H : KLocalLine n K) (β : ℝ) (v : ℕ) (hv1 : K ≤ v) (hv2 : v ≤ n) :
    HasSum (fun t : ℕ => (((β ^ t / (t ! : ℝ)) : ℝ) : ℂ) •
      (if t = 0 then 1 else ∑ ℓ ∈ Finset.range (v + 1), termR H t ℓ))
      (NormedSpace.exp ((-(β : ℂ)) • (H.hamPrefix v - H.hamFirst)) *
        NormedSpace.exp ((β : ℂ) • H.hamPrefix v)) := by
  have hS := exp_prod_series' (H.hamPrefix v - H.hamFirst) (H.hamPrefix v) β
  simp only [term_eq] at hS
  have hf : (fun t : ℕ => (((β ^ t / (t ! : ℝ)) : ℝ) : ℂ) •
      (if t = 0 then 1 else ∑ ℓ ∈ Finset.range (v + 1), termR H t ℓ)) =
      (fun t : ℕ => (((β ^ t / (t ! : ℝ)) : ℝ) : ℂ) • ∑ k ∈ Finset.range (t + 1),
        ((t.choose k : ℕ) : ℂ) • ((-(H.hamPrefix v - H.hamFirst)) ^ k * (H.hamPrefix v) ^ (t - k))) := by
    funext t
    by_cases ht : t = 0
    · subst ht; simp
    · rw [if_neg ht, key_uR H v hv1 hv2 t (by omega)]
  rw [hf]
  exact hS

lemma hamPrefix_ge (H : KLocalLine n K) (m : ℕ) (hm : n ≤ m) : H.hamPrefix m = H.ham := by
  unfold KLocalLine.hamPrefix KLocalLine.ham
  congr 1
  apply Finset.filter_true_of_mem
  intro j hj
  simp only [Finset.mem_Icc] at hj
  omega

end final84


section concat

lemma Icc_eq' (a b : ℕ) (ha : 1 ≤ a) (h : Finset.Icc 1 a = Finset.Icc 1 b) : a = b := by
  have h1 : a ∈ Finset.Icc 1 b := by rw [← h]; simp; omega
  simp at h1
  have h2 : b ∈ Finset.Icc 1 a := by rw [h]; simp; omega
  simp at h2
  omega

variable {K : ℕ}

lemma fin_cases_add {t τ : ℕ} (s : Fin (t + τ)) :
    (∃ s' : Fin t, s = Fin.castAdd τ s') ∨ (∃ r : Fin τ, s = Fin.natAdd t r) := by
  refine Fin.addCases (fun s' => Or.inl ⟨s', rfl⟩) (fun r => Or.inr ⟨r, rfl⟩) s

lemma append_union {t τ N' : ℕ} (e : Fin t → Fin N') (i : Fin τ → Fin N') :
    Finset.univ.biUnion (fun s : Fin (t + τ) => edgeSites K ((Fin.append e i s).val + 1)) =
      growthUnion K (fun r => (e r).val + 1) ∪
        Finset.univ.biUnion (fun r : Fin τ => edgeSites K ((i r).val + 1)) := by
  ext v
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union, growthUnion]
  constructor
  · rintro ⟨s, hs⟩
    rcases fin_cases_add s with ⟨s', rfl⟩ | ⟨r, rfl⟩
    · left; exact ⟨s', by simpa [Fin.append_left] using hs⟩
    · right; exact ⟨r, by simpa [Fin.append_right] using hs⟩
  · rintro (⟨s', hs⟩ | ⟨r, hr⟩)
    · exact ⟨Fin.castAdd τ s', by simpa [Fin.append_left] using hs⟩
    · exact ⟨Fin.natAdd t r, by simpa [Fin.append_right] using hr⟩

lemma append_valid {t τ : ℕ} (ht : 1 ≤ t) (lam ℓ : ℕ) (e : Fin t → Fin (n + 1 - K))
    (i : Fin τ → Fin (n + 1 - K)) (he : e ∈ growthSeqs K n t lam)
    (hi : i ∈ KLocalLine.contSeqs K n τ lam ℓ) :
    Fin.append e i ∈ growthSeqs K n (t + τ) ℓ := by
  simp only [growthSeqs, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
  simp only [KLocalLine.contSeqs, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  obtain ⟨⟨_, he0, hestep⟩, heU⟩ := he
  obtain ⟨_, hmeet, hiU⟩ := hi
  refine ⟨⟨by omega, ?_, ?_⟩, ?_⟩
  · intro s hs
    rcases fin_cases_add s with ⟨s', rfl⟩ | ⟨r, rfl⟩
    · simp only [Fin.append_left]
      exact he0 s' (by simpa using hs)
    · simp at hs; omega
  · intro s hs
    rcases fin_cases_add s with ⟨s', rfl⟩ | ⟨r, rfl⟩
    · simp only [Fin.append_left]
      obtain ⟨v, hv⟩ := hestep s' (by simpa using hs)
      refine ⟨v, ?_⟩
      rw [Finset.mem_inter] at hv ⊢
      refine ⟨hv.1, ?_⟩
      rw [Finset.mem_biUnion] at hv ⊢
      obtain ⟨q, hq, hvq⟩ := hv.2
      refine ⟨Fin.castAdd τ q, ?_, by simpa [Fin.append_left] using hvq⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      rw [Fin.lt_def] at hq ⊢
      simpa using hq
    · simp only [Fin.append_right]
      obtain ⟨v, hv⟩ := hmeet r
      refine ⟨v, ?_⟩
      rw [Finset.mem_inter] at hv ⊢
      refine ⟨hv.1, ?_⟩
      rw [Finset.mem_biUnion]
      rcases Finset.mem_union.mp hv.2 with hv2 | hv2
      · rw [← heU] at hv2
        simp only [growthUnion, Finset.mem_biUnion, Finset.mem_univ, true_and] at hv2
        obtain ⟨q, hq⟩ := hv2
        refine ⟨Fin.castAdd τ q, ?_, by simpa [Fin.append_left] using hq⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [Fin.lt_def]
        simp only [Fin.coe_castAdd, Fin.coe_natAdd]
        omega
      · rw [Finset.mem_biUnion] at hv2
        obtain ⟨q, hq, hvq⟩ := hv2
        refine ⟨Fin.natAdd t q, ?_, by simpa [Fin.append_right] using hvq⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
        rw [Fin.lt_def] at hq ⊢
        simp only [Fin.coe_natAdd]
        omega
  · unfold growthUnion
    rw [append_union, heU]
    exact hiU

lemma concat_count (t τ ℓ m : ℕ) (ht : 1 ≤ t) :
    ∑ lam ∈ Finset.Icc (m + 1) ℓ, (growthCount K n t lam : ℝ) *
      ((KLocalLine.contSeqs K n τ lam ℓ).card : ℝ) ≤ (growthCount K n (t + τ) ℓ : ℝ) := by
  have hnat : ∑ lam ∈ Finset.Icc (m + 1) ℓ, growthCount K n t lam *
      (KLocalLine.contSeqs K n τ lam ℓ).card ≤ growthCount K n (t + τ) ℓ := by
    have hcard : ∑ lam ∈ Finset.Icc (m + 1) ℓ, growthCount K n t lam *
        (KLocalLine.contSeqs K n τ lam ℓ).card =
        ((Finset.Icc (m + 1) ℓ).sigma (fun lam =>
          growthSeqs K n t lam ×ˢ KLocalLine.contSeqs K n τ lam ℓ)).card := by
      rw [Finset.card_sigma]
      apply Finset.sum_congr rfl
      intro lam _
      rw [Finset.card_product]
      rfl
    rw [hcard]
    unfold growthCount
    apply Finset.card_le_card_of_injOn (fun x => Fin.append x.2.1 x.2.2)
    · intro x hx
      rw [Finset.coe_sigma] at hx
      simp only [Set.mem_sigma_iff, Finset.mem_coe, Finset.mem_product] at hx
      exact append_valid ht x.1 ℓ x.2.1 x.2.2 hx.2.1 hx.2.2
    · intro x hx y hy hxy
      rw [Finset.coe_sigma] at hx hy
      simp only [Set.mem_sigma_iff, Finset.mem_coe, Finset.mem_product] at hx hy
      simp only at hxy
      have h1 : x.2.1 = y.2.1 := by
        funext s
        have := congrFun hxy (Fin.castAdd τ s)
        simpa [Fin.append_left] using this
      have h2 : x.2.2 = y.2.2 := by
        funext s
        have := congrFun hxy (Fin.natAdd t s)
        simpa [Fin.append_right] using this
      have hx1 := hx.2.1
      have hy1 := hy.2.1
      simp only [growthSeqs, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hy1
      have hl : x.1 = y.1 := by
        have hU := hx1.2.symm.trans (h1 ▸ hy1.2)
        have hxm := hx.1
        simp only [Finset.mem_Icc] at hxm
        exact Icc_eq' _ _ (by omega) hU
      obtain ⟨x1, x2, x3⟩ := x
      obtain ⟨y1, y2, y3⟩ := y
      simp only at h1 h2 hl
      subst hl h1 h2
      rfl
  exact_mod_cast hnat

end concat


section l86

variable {K : ℕ}

lemma commChain_opNorm (H : KLocalLine n K) :
    ∀ (l : List ℕ) (Y : Op n), (∀ j ∈ l, j ∈ Finset.Icc 1 (n + 1 - K)) →
      opNorm (l.foldl (fun Z j => H.term j * Z - Z * H.term j) Y) ≤ 2 ^ l.length * opNorm Y := by
  intro l
  induction l with
  | nil => intro Y _; simp
  | cons j l ih =>
    intro Y hl
    rw [List.foldl_cons, List.length_cons, pow_succ]
    have hj := H.norm_le j (hl j List.mem_cons_self)
    have h1 := comm_bound (H.term j) Y hj
    calc _ ≤ 2 ^ l.length * opNorm (H.term j * Y - Y * H.term j) :=
          ih _ (fun j' hj' => hl j' (List.mem_cons_of_mem _ hj'))
      _ ≤ 2 ^ l.length * (2 * opNorm Y) := by gcongr
      _ = 2 ^ l.length * 2 * opNorm Y := by ring

lemma shellComm_bound (H : KLocalLine n K) (β : ℝ) (m t τ ℓ : ℕ) (ht : 1 ≤ t) :
    opNorm (H.shellComm β m t τ ℓ) ≤
      opNorm (H.arakiM β m)⁻¹ * (2 ^ (t + τ) * (growthCount K n (t + τ) ℓ : ℝ)) := by
  unfold KLocalLine.shellComm
  have hS : ∀ lam, opNorm (H.shellTerm β m t lam) ≤
      opNorm (H.arakiM β m)⁻¹ * (2 ^ t * (growthCount K n t lam : ℝ)) := by
    intro lam
    unfold KLocalLine.shellTerm
    calc _ ≤ opNorm (H.arakiM β m)⁻¹ * opNorm (H.arakiTerm t lam) := opNorm_mul_le _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (arakiTerm_norm' H t lam) (opNorm_nonneg _)
  have hC : ∀ lam, opNorm (∑ i ∈ KLocalLine.contSeqs K n τ lam ℓ,
      H.commChain i (H.shellTerm β m t lam)) ≤
      ((KLocalLine.contSeqs K n τ lam ℓ).card : ℝ) * (2 ^ τ *
        (opNorm (H.arakiM β m)⁻¹ * (2 ^ t * (growthCount K n t lam : ℝ)))) := by
    intro lam
    calc _ ≤ ∑ i ∈ KLocalLine.contSeqs K n τ lam ℓ, opNorm (H.commChain i (H.shellTerm β m t lam)) :=
          opNorm_sum_le _ _
      _ ≤ ∑ _i ∈ KLocalLine.contSeqs K n τ lam ℓ, (2 ^ τ *
            (opNorm (H.arakiM β m)⁻¹ * (2 ^ t * (growthCount K n t lam : ℝ)))) := by
          apply Finset.sum_le_sum
          intro i _
          have := commChain_opNorm H (List.ofFn (fun s => (i s).val + 1)) (H.shellTerm β m t lam)
            (by
              intro j hj
              rw [List.mem_ofFn] at hj
              obtain ⟨s, rfl⟩ := hj
              simp only [Finset.mem_Icc]; have := (i s).isLt; omega)
          rw [List.length_ofFn] at this
          calc opNorm (H.commChain i (H.shellTerm β m t lam)) ≤ 2 ^ τ * opNorm (H.shellTerm β m t lam) :=
                this
            _ ≤ _ := by gcongr; exact hS lam
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hM0 : 0 ≤ opNorm (H.arakiM β m)⁻¹ := opNorm_nonneg _
  calc _ ≤ ∑ lam ∈ Finset.Icc (m + 1) ℓ, opNorm (∑ i ∈ KLocalLine.contSeqs K n τ lam ℓ,
        H.commChain i (H.shellTerm β m t lam)) := opNorm_sum_le _ _
    _ ≤ ∑ lam ∈ Finset.Icc (m + 1) ℓ, ((KLocalLine.contSeqs K n τ lam ℓ).card : ℝ) * (2 ^ τ *
        (opNorm (H.arakiM β m)⁻¹ * (2 ^ t * (growthCount K n t lam : ℝ)))) :=
        Finset.sum_le_sum (fun lam _ => hC lam)
    _ = opNorm (H.arakiM β m)⁻¹ * (2 ^ (t + τ) * ∑ lam ∈ Finset.Icc (m + 1) ℓ,
        (growthCount K n t lam : ℝ) * ((KLocalLine.contSeqs K n τ lam ℓ).card : ℝ)) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro lam _
        rw [pow_add]
        ring
    _ ≤ opNorm (H.arakiM β m)⁻¹ * (2 ^ (t + τ) * (growthCount K n (t + τ) ℓ : ℝ)) := by
        gcongr
        exact concat_count t τ ℓ m ht

lemma theta8_le : Real.exp (1 / Real.log (Real.exp 8)) * Real.log (Real.exp 8 + 1 / 2) /
    (Real.log (Real.exp 8) - Real.log (Real.log (Real.exp 8))) ≤ 1.6 := by
  rw [Real.log_exp]
  have hl2 := Real.log_two_lt_d9
  have h8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
  have hden : 5.9 ≤ 8 - Real.log 8 := by rw [h8]; linarith
  have he8 : 9 ≤ Real.exp 8 := by linarith [Real.add_one_le_exp (8 : ℝ)]
  have hnum : Real.log (Real.exp 8 + 1 / 2) ≤ 8.06 := by
    have : Real.exp 8 + 1 / 2 = Real.exp 8 * (1 + 1 / (2 * Real.exp 8)) := by
      field_simp
    rw [this, Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp]
    have h1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + 1 / (2 * Real.exp 8))
    have h2 : 1 / (2 * Real.exp 8) ≤ 0.06 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    linarith
  have hnum0 : 0 ≤ Real.log (Real.exp 8 + 1 / 2) := Real.log_nonneg (by linarith)
  have he18 : Real.exp (1 / 8) ≤ 8 / 7 := by
    have h := Real.add_one_le_exp (-(1 / 8 : ℝ))
    have h2 : Real.exp (1 / 8) * Real.exp (-(1 / 8)) = 1 := by
      rw [← Real.exp_add]; simp
    have hp := Real.exp_pos (1 / 8 : ℝ)
    nlinarith
  calc Real.exp (1 / 8) * Real.log (Real.exp 8 + 1 / 2) / (8 - Real.log 8)
      ≤ Real.exp (1 / 8) * Real.log (Real.exp 8 + 1 / 2) / 5.9 := by
        apply div_le_div_of_nonneg_left _ (by norm_num) hden
        exact mul_nonneg (Real.exp_pos _).le hnum0
    _ ≤ (8 / 7) * 8.06 / 5.9 := by gcongr
    _ ≤ 1.6 := by norm_num

lemma log_le_div_e (K : ℝ) (hK : 0 < K) : Real.log K ≤ 10 / 27 * K := by
  have h := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < K / Real.exp 1)
  rw [Real.log_div hK.ne' (Real.exp_pos 1).ne', Real.log_exp] at h
  have he := Real.exp_one_gt_d9
  have he' : (27 : ℝ) / 10 ≤ Real.exp 1 := by norm_num at he ⊢; linarith
  have : K / Real.exp 1 ≤ 10 / 27 * K := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  linarith

end l86


section l86b

variable {K : ℕ}

lemma opNorm_hasSum_le2 {ι : Type} (f : ι → Op n) (M : Op n) (hM : HasSum f M) (g : ι → ℝ) (b : ℝ)
    (hg : HasSum g b) (hfg : ∀ t, opNorm (f t) ≤ g t) : opNorm M ≤ b := by
  let Φm : Op n →ₗ[ℂ] (EuclideanSpace ℂ (Config n) →L[ℂ] EuclideanSpace ℂ (Config n)) :=
    { toFun := fun X => Matrix.toEuclideanCLM (n := Config n) (𝕜 := ℂ) X
      map_add' := fun X Y => map_add _ X Y
      map_smul' := fun c X => map_smul _ c X }
  have hcont : Continuous Φm := LinearMap.continuous_of_finiteDimensional Φm
  have h2 := hM.map Φm hcont
  exact h2.norm_le_of_bounded hg hfg

lemma opNorm_rsmul (r : ℝ) (hr : 0 ≤ r) (X : Op n) : opNorm (r • X) = r * opNorm X := by
  rw [← algebraMap_smul ℂ r X]
  unfold opNorm
  rw [map_smul, norm_smul, Complex.coe_algebraMap, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hr]

lemma hasSum_geom_shift (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a < 1) (t0 : ℕ) :
    HasSum (fun t : ℕ => if t0 ≤ t then a ^ t else 0) (a ^ t0 * (1 - a)⁻¹) := by
  rw [← hasSum_nat_add_iff' t0]
  have h0 : ∑ i ∈ Finset.range t0, (if t0 ≤ i then a ^ i else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [Finset.mem_range] at hi
    rw [if_neg (by omega)]
  rw [h0, sub_zero]
  have hg := (hasSum_geometric_of_lt_one ha0 ha1).mul_left (a ^ t0)
  have hfun : (fun t : ℕ => if t0 ≤ t + t0 then a ^ (t + t0) else 0) =
      (fun t : ℕ => a ^ t0 * a ^ t) := by
    funext t
    rw [if_pos (by omega), pow_add]
    ring
  rw [hfun]
  exact hg

set_option maxHeartbeats 2000000 in
lemma quasi_norm (H : KLocalLine n K) (β : ℝ) (hβ : 1 / 2 ≤ β) (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (m : ℕ) (hm : m = ⌈Real.exp (2 * ((K : ℝ) * (5 + Real.log (1 / γ))) * β)⌉₊)
    (ℓ : ℕ) (hℓ : ℓ ∈ Finset.Icc (m + 1) n)
    (hMinv : opNorm (H.arakiM β m)⁻¹ ≤ Real.exp (Real.exp (9 * β * K))) :
    opNorm (H.quasiTerm β m ℓ) ≤ γ ^ ℓ := by
  have hK := H.two_le
  have hKr : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hK0 : (0 : ℝ) < K := by linarith
  simp only [Finset.mem_Icc] at hℓ
  set L := Real.log (1 / γ) with hL
  have hL0 : 0 < L := Real.log_pos (by rw [lt_div_iff₀ hγ0]; linarith)
  have hγL : 1 / γ = Real.exp L := by rw [hL, Real.exp_log (by positivity)]
  set C : ℝ := Real.exp 1 / γ with hCdef
  have hCexp : C = Real.exp (1 + L) := by
    rw [hCdef, Real.exp_add, ← hγL]; ring
  have hC1 : 1 ≤ C := by rw [hCexp]; exact Real.one_le_exp (by linarith)
  set t0 := (m + K - 1) / K with ht0
  -- basic estimates on m and t0
  have hmexp : Real.exp (2 * ((K : ℝ) * (5 + L)) * β) ≤ m := by rw [hm]; exact Nat.le_ceil _
  have hKt0 : (m : ℝ) ≤ K * t0 := by
    have h1 := Nat.div_add_mod (m + K - 1) K
    have h2 := Nat.mod_lt (m + K - 1) (by omega : K > 0)
    have : m ≤ K * t0 := by
      rw [ht0]
      generalize K * ((m + K - 1) / K) = P at h1 ⊢
      omega
    exact_mod_cast this
  have ht0pos : (0 : ℝ) < t0 := by
    have : (0 : ℝ) < m := lt_of_lt_of_le (Real.exp_pos _) hmexp
    nlinarith
  have hlogt0 : 2 * ((K : ℝ) * (5 + L)) * β - Real.log K ≤ Real.log t0 := by
    have h1 : Real.exp (2 * ((K : ℝ) * (5 + L)) * β) / K ≤ t0 := by
      rw [div_le_iff₀ hK0]; linarith
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_div (Real.exp_pos _).ne' hK0.ne', Real.log_exp] at h2
    exact h2
  have hlogK := log_le_div_e (K : ℝ) hK0
  have hbig : 5 * K + K * L ≤ 2 * ((K : ℝ) * (5 + L)) * β := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hβ) (mul_nonneg hK0.le (by linarith : (0:ℝ) ≤ 5 + L))]
  -- η = e^8 condition
  have hCpow : C ^ (K - 1) = Real.exp (((K : ℝ) - 1) * (1 + L)) := by
    rw [hCexp, ← Real.exp_nat_mul]
    congr 1
    rw [Nat.cast_sub (by omega)]
    simp
  have hη : ∀ s : ℕ, t0 ≤ s → Real.exp 8 * C ^ (K - 1) ≤ (s : ℝ) := by
    intro s hs
    have hs' : (t0 : ℝ) ≤ s := by exact_mod_cast hs
    rw [hCpow, ← Real.exp_add]
    calc Real.exp (8 + ((K : ℝ) - 1) * (1 + L)) ≤ Real.exp (Real.log t0) := by
          apply Real.exp_le_exp.mpr
          have e1 : ((K : ℝ) - 1) * (1 + L) = K + K * L - 1 - L := by ring
          rw [e1]
          linarith
      _ = t0 := Real.exp_log ht0pos
      _ ≤ s := hs'
  -- the ratio bound
  set Θ := Real.exp (1 / Real.log (Real.exp 8)) * Real.log (Real.exp 8 + 1 / 2) /
    (Real.log (Real.exp 8) - Real.log (Real.log (Real.exp 8))) with hΘ
  have hΘle : Θ ≤ 1.6 := theta8_le
  have hΘ0 : 0 ≤ Θ := by
    rw [hΘ, Real.log_exp]
    have h8 : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
    have hl2 := Real.log_two_lt_d9
    have : 0 < 8 - Real.log 8 := by rw [h8]; linarith
    have : 0 ≤ Real.log (Real.exp 8 + 1 / 2) := Real.log_nonneg (by linarith [Real.add_one_le_exp (8:ℝ)])
    positivity
  have hratio : ∀ s : ℕ, t0 ≤ s →
      4 * β * Θ * ((K : ℝ) - 1) / Real.log ((s : ℝ) / C ^ (K - 1) + 1 / 2) ≤ 0.9 := by
    intro s hs
    have hs' : (t0 : ℝ) ≤ s := by exact_mod_cast hs
    have hCp : 0 < C ^ (K - 1) := by positivity
    have hQ : 10 * K * β - Real.log K - K + 1 ≤ Real.log ((s : ℝ) / C ^ (K - 1) + 1 / 2) := by
      have h1 : Real.log ((t0 : ℝ) / C ^ (K - 1)) ≤ Real.log ((s : ℝ) / C ^ (K - 1) + 1 / 2) := by
        apply Real.log_le_log (by positivity)
        have : (t0 : ℝ) / C ^ (K - 1) ≤ (s : ℝ) / C ^ (K - 1) := by gcongr
        linarith
      have hlogC : Real.log (C ^ (K - 1)) = ((K : ℝ) - 1) * (1 + L) := by
        rw [hCpow, Real.log_exp]
      rw [Real.log_div ht0pos.ne' hCp.ne', hlogC] at h1
      have hKL : 0 ≤ (K : ℝ) * L * (2 * β - 1) := mul_nonneg (mul_nonneg hK0.le hL0.le) (by linarith)
      have e1 : ((K : ℝ) - 1) * (1 + L) = K + K * L - 1 - L := by ring
      rw [e1] at h1
      nlinarith [hKL, hlogt0, h1, hL0]
    have hKβ : (K : ℝ) / 2 ≤ K * β := by nlinarith
    have hQpos : 0 < 10 * K * β - Real.log K - K + 1 := by nlinarith
    rw [div_le_iff₀ (by linarith)]
    have hΘle' : Θ ≤ 8 / 5 := by have := hΘle; norm_num at this ⊢; linarith
    have hK1 : (0 : ℝ) ≤ (K : ℝ) - 1 := by linarith
    have h1 : 4 * β * Θ * ((K : ℝ) - 1) ≤ 4 * β * (8 / 5) * ((K : ℝ) - 1) := by
      apply mul_le_mul_of_nonneg_right _ hK1
      apply mul_le_mul_of_nonneg_left hΘle' (by positivity)
    have h2 : 4 * β * (8 / 5) * ((K : ℝ) - 1) ≤ 9 / 10 * (10 * K * β - Real.log K - K + 1) := by
      nlinarith
    have h3 : (9 / 10 : ℝ) * (10 * K * β - Real.log K - K + 1) ≤
        9 / 10 * Real.log ((s : ℝ) / C ^ (K - 1) + 1 / 2) := by linarith
    have h4 : (0.9 : ℝ) = 9 / 10 := by norm_num
    rw [h4]
    linarith
  -- t0 is large
  have ht044 : 44 ≤ t0 := by
    have h1 : Real.exp (5 * K) ≤ Real.exp (2 * ((K : ℝ) * (5 + L)) * β) :=
      Real.exp_le_exp.mpr (by linarith [hbig, mul_nonneg hK0.le hL0.le])
    have h2 := Real.pow_div_factorial_le_exp (5 * (K : ℝ)) (by positivity) 3
    have h3 : (44 : ℝ) * K ≤ (5 * (K : ℝ)) ^ 3 / (3 ! : ℝ) := by
      have hf : ((3 ! : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
      rw [hf]
      have hK2 : (4 : ℝ) ≤ (K : ℝ) ^ 2 := by nlinarith
      have hK3 : 4 * (K : ℝ) ≤ (K : ℝ) ^ 3 := by
        have : (K : ℝ) ^ 3 = K * K ^ 2 := by ring
        rw [this]; nlinarith
      have : (5 * (K : ℝ)) ^ 3 / 6 = 125 / 6 * (K : ℝ) ^ 3 := by ring
      rw [this]
      nlinarith
    have : (44 : ℝ) ≤ t0 := by nlinarith
    exact_mod_cast this
  -- the summand bound
  set A := Real.exp (Real.exp (9 * β * K)) * (γ / Real.exp 1) ^ ℓ with hA
  have hA0 : 0 ≤ A := by positivity
  set f : ℕ × ℕ → ℝ := fun p => A * ((if t0 ≤ p.1 then (0.9 : ℝ) ^ p.1 else 0) * (0.9 : ℝ) ^ p.2) with hf
  have hfs : HasSum f (A * (((0.9 : ℝ) ^ t0 * (1 - 0.9)⁻¹) * (1 - 0.9)⁻¹)) := by
    have h1 := hasSum_geom_shift (0.9 : ℝ) (by norm_num) (by norm_num) t0
    have h2 := hasSum_geometric_of_lt_one (r := (0.9 : ℝ)) (by norm_num) (by norm_num)
    have hs1 : Summable (fun p : ℕ × ℕ => (if t0 ≤ p.1 then (0.9 : ℝ) ^ p.1 else 0) * (0.9 : ℝ) ^ p.2) :=
      h1.summable.mul_of_nonneg h2.summable (fun t => by dsimp only; split_ifs <;> positivity)
        (fun t => by positivity)
    have h3 := h1.mul h2 hs1
    exact h3.mul_left A
  have hbound : ∀ p : ℕ × ℕ, opNorm (if (m + K - 1) / K ≤ p.1 then
      (β ^ (p.1 + p.2) / ((p.1)! * (p.2)! : ℝ)) • H.shellComm β m p.1 p.2 ℓ else 0) ≤ f p := by
    intro p
    obtain ⟨t, τ⟩ := p
    simp only [hf]
    by_cases ht : (m + K - 1) / K ≤ t
    · rw [if_pos ht, if_pos ht]
      have ht1 : 1 ≤ t := le_trans (by omega) ht
      have hr0 : 0 ≤ β ^ (t + τ) / ((t)! * (τ)! : ℝ) := by positivity
      rw [opNorm_rsmul _ hr0]
      have hsc := shellComm_bound H β m t τ ℓ ht1
      have hs : t0 ≤ t + τ := le_trans ht (by omega)
      have h73 := ThermalMPSChain.theorem_7_3 n K hK C (Real.exp 8) hC1
        (by linarith [Real.add_one_le_exp (8 : ℝ)]) (t + τ) (hη (t + τ) hs)
      have hP : C ^ ℓ * (growthCount K n (t + τ) ℓ : ℝ) ≤
          ((t + τ)! : ℝ) * (Θ * ((K : ℝ) - 1) / Real.log (((t + τ : ℕ) : ℝ) / C ^ (K - 1) + 1 / 2)) ^ (t + τ) := by
        refine le_trans ?_ h73
        exact Finset.single_le_sum (f := fun l => C ^ l * (growthCount K n (t + τ) l : ℝ))
          (fun l _ => by positivity) (Finset.mem_range.mpr (by omega))
      set Lg := Real.log (((t + τ : ℕ) : ℝ) / C ^ (K - 1) + 1 / 2) with hLg
      have hLg0 : 0 < Lg := by
        have := hratio (t + τ) hs
        have hQ : 0 < Real.log (((t + τ : ℕ) : ℝ) / C ^ (K - 1) + 1 / 2) := by
          apply Real.log_pos
          have : 1 ≤ ((t + τ : ℕ) : ℝ) / C ^ (K - 1) := by
            rw [le_div_iff₀ (by positivity)]
            have := hη (t + τ) hs
            nlinarith [Real.add_one_le_exp (8 : ℝ), pow_pos (lt_of_lt_of_le zero_lt_one hC1) (K - 1)]
          linarith
        exact hQ
      have hρ := hratio (t + τ) hs
      rw [← hLg] at hρ
      have hρ' : 4 * β * Θ * ((K : ℝ) - 1) / Lg ≤ 0.9 := hρ
      have hρ0 : 0 ≤ 4 * β * Θ * ((K : ℝ) - 1) / Lg := by
        have : (0 : ℝ) ≤ (K : ℝ) - 1 := by linarith
        positivity
      have hchoose : (((t + τ)! : ℝ) / ((t)! * (τ)! : ℝ)) ≤ 2 ^ (t + τ) := by
        have h1 := Nat.add_choose_mul_factorial_mul_factorial t τ
        have h2 := Nat.choose_le_two_pow (t + τ) τ
        have h1' : (((t + τ).choose τ : ℕ) : ℝ) * (t ! : ℝ) * (τ ! : ℝ) = ((t + τ)! : ℝ) := by
          exact_mod_cast h1
        rw [← h1', div_le_iff₀ (by positivity)]
        have h2' : (((t + τ).choose τ : ℕ) : ℝ) ≤ 2 ^ (t + τ) := by exact_mod_cast h2
        calc (((t + τ).choose τ : ℕ) : ℝ) * (t ! : ℝ) * (τ ! : ℝ)
            = (((t + τ).choose τ : ℕ) : ℝ) * ((t ! : ℝ) * (τ ! : ℝ)) := by ring
          _ ≤ 2 ^ (t + τ) * ((t ! : ℝ) * (τ ! : ℝ)) := by gcongr
      have hCℓ : (0 : ℝ) < C ^ ℓ := by positivity
      have hPle : (growthCount K n (t + τ) ℓ : ℝ) ≤ (γ / Real.exp 1) ^ ℓ *
          (((t + τ)! : ℝ) * (Θ * ((K : ℝ) - 1) / Lg) ^ (t + τ)) := by
        have hinv : (γ / Real.exp 1) ^ ℓ * C ^ ℓ = 1 := by
          rw [← mul_pow, hCdef]
          field_simp
          simp
        calc (growthCount K n (t + τ) ℓ : ℝ) = (γ / Real.exp 1) ^ ℓ * (C ^ ℓ * (growthCount K n (t + τ) ℓ : ℝ)) := by
              rw [← mul_assoc, hinv, one_mul]
          _ ≤ _ := by gcongr
      calc β ^ (t + τ) / ((t)! * (τ)! : ℝ) * opNorm (H.shellComm β m t τ ℓ)
          ≤ β ^ (t + τ) / ((t)! * (τ)! : ℝ) * (Real.exp (Real.exp (9 * β * K)) *
              (2 ^ (t + τ) * ((γ / Real.exp 1) ^ ℓ *
                (((t + τ)! : ℝ) * (Θ * ((K : ℝ) - 1) / Lg) ^ (t + τ))))) := by
            gcongr
            calc opNorm (H.shellComm β m t τ ℓ)
                ≤ opNorm (H.arakiM β m)⁻¹ * (2 ^ (t + τ) * (growthCount K n (t + τ) ℓ : ℝ)) := hsc
              _ ≤ _ := by gcongr
        _ = A * ((((t + τ)! : ℝ) / ((t)! * (τ)! : ℝ)) * (2 * β * (Θ * ((K : ℝ) - 1)) / Lg) ^ (t + τ)) := by
            rw [hA]
            have hf1 : ((t)! : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero t
            have hf2 : ((τ)! : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero τ
            have hLg' : Lg ≠ 0 := hLg0.ne'
            have he1 : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
            rw [div_pow, div_pow, div_pow, mul_pow, mul_pow, mul_pow, mul_pow]
            field_simp
        _ ≤ A * (2 ^ (t + τ) * (2 * β * (Θ * ((K : ℝ) - 1)) / Lg) ^ (t + τ)) := by
            have hK1 : (0 : ℝ) ≤ (K : ℝ) - 1 := by linarith
            have hb0 : 0 ≤ (2 * β * (Θ * ((K : ℝ) - 1)) / Lg) :=
              div_nonneg (mul_nonneg (by positivity) (mul_nonneg hΘ0 hK1)) hLg0.le
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hchoose (pow_nonneg hb0 _)) hA0
        _ = A * ((4 * β * Θ * ((K : ℝ) - 1) / Lg) ^ (t + τ)) := by
            rw [← mul_pow]
            congr 2
            ring
        _ ≤ A * ((0.9 : ℝ) ^ (t + τ)) := by gcongr
        _ = A * ((0.9 : ℝ) ^ t * (0.9 : ℝ) ^ τ) := by rw [pow_add]
    · rw [if_neg ht, if_neg ht]
      simp only [zero_mul, mul_zero]
      unfold opNorm
      simp
  -- conclude
  have hq : HasSum (fun p : ℕ × ℕ => if (m + K - 1) / K ≤ p.1 then
      (β ^ (p.1 + p.2) / ((p.1)! * (p.2)! : ℝ)) • H.shellComm β m p.1 p.2 ℓ else 0)
      (H.quasiTerm β m ℓ) := (g_summable H β m ℓ).hasSum
  have hle := opNorm_hasSum_le2 _ _ hq f _ hfs hbound
  refine le_trans hle ?_
  -- numerics
  have h09 : (0.9 : ℝ) ^ t0 ≤ (0.9 : ℝ) ^ 44 := pow_le_pow_of_le_one (by norm_num) (by norm_num) ht044
  have h0944 : (0.9 : ℝ) ^ 44 ≤ 0.01 := by norm_num
  have hexpℓ : Real.exp (Real.exp (9 * β * K)) * (1 / Real.exp 1) ^ ℓ ≤ 1 := by
    rw [one_div, inv_pow, ← Real.exp_nat_mul, mul_one, ← Real.exp_neg, ← Real.exp_add]
    apply Real.exp_le_one_iff.mpr
    have h1 : Real.exp (9 * β * K) ≤ Real.exp (2 * ((K : ℝ) * (5 + L)) * β) :=
      Real.exp_le_exp.mpr (by
        nlinarith [mul_nonneg hK0.le (by linarith : (0:ℝ) ≤ β),
          mul_nonneg (mul_nonneg hK0.le hL0.le) (by linarith : (0:ℝ) ≤ β)])
    have h2 : (m : ℝ) + 1 ≤ ℓ := by exact_mod_cast hℓ.1
    linarith
  have hγe : (γ / Real.exp 1) ^ ℓ = γ ^ ℓ * (1 / Real.exp 1) ^ ℓ := by
    rw [← mul_pow]; congr 1; ring
  rw [hA, hγe]
  have hγℓ : 0 ≤ γ ^ ℓ := by positivity
  have hX : 0 ≤ Real.exp (Real.exp (9 * β * K)) * (1 / Real.exp 1) ^ ℓ := by positivity
  calc Real.exp (Real.exp (9 * β * K)) * (γ ^ ℓ * (1 / Real.exp 1) ^ ℓ) *
        ((0.9 : ℝ) ^ t0 * (1 - 0.9)⁻¹ * (1 - 0.9)⁻¹)
      = γ ^ ℓ * (Real.exp (Real.exp (9 * β * K)) * (1 / Real.exp 1) ^ ℓ) *
          ((0.9 : ℝ) ^ t0 * 100) := by norm_num; ring
    _ ≤ γ ^ ℓ * 1 * (0.01 * 100) := by
        gcongr
        linarith
    _ = γ ^ ℓ := by norm_num

end l86b


section gen81
variable {K : ℕ}

lemma araki_norm_bound2 (hK : 2 ≤ K) (β β0 : ℝ) (hβ : 0 ≤ β) (hββ0 : β ≤ β0) (hb0 : 1 / 2 ≤ β0) (u : ℕ) (hun : u ≤ n)
    (X : Op n) (E : ℕ → ℕ → Op n)
    (hX : HasSum (fun t : ℕ => (((β ^ t / (t ! : ℝ)) : ℝ) : ℂ) •
      (if t = 0 then 1 else ∑ ℓ ∈ Finset.range (u + 1), E t ℓ)) X)
    (hE : ∀ t ℓ, opNorm (E t ℓ) ≤ 2 ^ t * (growthCount K n t ℓ : ℝ)) :
    opNorm X ≤ Real.exp (Real.exp (9 * β0 * K)) := by
  have hβ0 : 0 < β0 := by linarith
  set N : ℕ → ℝ := fun t => ∑ ℓ ∈ Finset.range (u + 1), (growthCount K n t ℓ : ℝ) with hNdef
  have hN0 : ∀ t, 0 ≤ N t := fun t => Finset.sum_nonneg (fun _ _ => by positivity)
  set g : ℕ → ℝ := fun t => β0 ^ t / (t ! : ℝ) * (if t = 0 then 1 else 2 ^ t * N t) with hg
  have hfg : ∀ t, opNorm ((((β ^ t / (t ! : ℝ)) : ℝ) : ℂ) •
      (if t = 0 then 1 else ∑ ℓ ∈ Finset.range (u + 1), E t ℓ)) ≤ g t := by
    intro t
    have hs : opNorm ((((β ^ t / (t ! : ℝ)) : ℝ) : ℂ) •
        (if t = 0 then 1 else ∑ ℓ ∈ Finset.range (u + 1), E t ℓ)) =
        β ^ t / (t ! : ℝ) * opNorm (if t = 0 then 1 else ∑ ℓ ∈ Finset.range (u + 1), E t ℓ) := by
      unfold opNorm
      rw [map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg (pow_nonneg hβ t) (Nat.cast_nonneg _))]
    rw [hs, hg]
    apply mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ hβ hββ0 t) (by positivity)) _
      (opNorm_nonneg _) (by positivity)
    split_ifs with h0
    · exact opNorm_one
    · calc opNorm (∑ ℓ ∈ Finset.range (u + 1), E t ℓ) ≤ ∑ ℓ ∈ Finset.range (u + 1), opNorm (E t ℓ) :=
            opNorm_sum_le _ _
        _ ≤ ∑ ℓ ∈ Finset.range (u + 1), 2 ^ t * (growthCount K n t ℓ : ℝ) :=
            Finset.sum_le_sum (fun ℓ _ => hE t ℓ)
        _ = 2 ^ t * N t := by rw [hNdef, Finset.mul_sum]
  have hsum : Summable g := by
    set c : ℝ := ((u + 1 : ℕ) : ℝ) with hc
    refine Summable.of_nonneg_of_le (fun t => ?_) (fun t => ?_)
      ((Real.summable_pow_div_factorial (2 * β0 * ((n + 1 - K : ℕ) : ℝ))).mul_left c)
    · simp only [hg]; split_ifs
      · positivity
      · exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (hN0 t))
    · simp only [hg]
      have hNt : N t ≤ c * ((n + 1 - K : ℕ) : ℝ) ^ t := by
        calc N t ≤ ∑ _ℓ ∈ Finset.range (u + 1), ((n + 1 - K : ℕ) : ℝ) ^ t :=
              Finset.sum_le_sum (fun ℓ _ => count_le_pow t ℓ)
          _ = c * ((n + 1 - K : ℕ) : ℝ) ^ t := by
              rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range]
      have hc1 : (1 : ℝ) ≤ c := by rw [hc]; norm_cast; omega
      split_ifs with h0
      · subst h0; simp; linarith
      · rw [mul_pow, mul_pow]
        have : β0 ^ t / (t ! : ℝ) * (2 ^ t * N t) ≤ β0 ^ t / (t ! : ℝ) * (2 ^ t * (c * ((n + 1 - K : ℕ) : ℝ) ^ t)) := by
          gcongr
        calc _ ≤ _ := this
          _ = c * (2 ^ t * β0 ^ t * ((n + 1 - K : ℕ) : ℝ) ^ t / (t ! : ℝ)) := by ring
  have hN1 : N 1 ≤ 1 := by
    rw [hNdef]
    calc ∑ ℓ ∈ Finset.range (u + 1), (growthCount K n 1 ℓ : ℝ)
        ≤ ∑ ℓ ∈ Finset.range (u + 1), (if ℓ = K then (1 : ℝ) else 0) := by
          apply Finset.sum_le_sum
          intro ℓ _
          have := count_one_K (n := n) hK ℓ
          by_cases hl : ℓ = K
          · rw [if_pos hl] at this ⊢; exact_mod_cast this
          · rw [if_neg hl] at this ⊢
            have h0 : growthCount K n 1 ℓ = 0 := by omega
            simp [h0]
      _ ≤ 1 := by rw [Finset.sum_ite_eq']; split_ifs <;> norm_num
  have hN : ∀ t : ℕ, 2 ≤ t → N t ≤ (t ! : ℝ) * ((Real.exp (1 / Real.log 2) * Real.log (2 + 1 / 2) /
      (Real.log 2 - Real.log (Real.log 2))) * ((K : ℝ) - 1) / Real.log ((t : ℝ) + 1 / 2)) ^ t := by
    intro t ht
    have h73 := ThermalMPSChain.theorem_7_3 n K hK 1 2 (le_refl _) (le_refl _) t (by
      simp; exact_mod_cast ht)
    simp only [one_pow, one_mul, div_one] at h73
    calc N t ≤ ∑ ℓ ∈ Finset.range (n + 1), (growthCount K n t ℓ : ℝ) := by
          rw [hNdef]
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro ℓ hℓ; simp at hℓ ⊢; omega
          · intro _ _ _; positivity
      _ ≤ _ := h73
  calc opNorm X ≤ ∑' t, g t := opNorm_hasSum_le _ X hX g hsum hfg
    _ ≤ Real.exp (Real.exp (9 * β0 * K)) := numeric hK β0 hb0 N hN0 hN1 hN hsum


set_option maxHeartbeats 2000000 in
lemma quasi_norm2 (H : KLocalLine n K) (β β0 : ℝ) (hβ : 0 ≤ β) (hββ0 : β ≤ β0) (hb0 : 1 / 2 ≤ β0) (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (m : ℕ) (hm : m = ⌈Real.exp (2 * ((K : ℝ) * (5 + Real.log (1 / γ))) * β0)⌉₊)
    (ℓ : ℕ) (hℓ : ℓ ∈ Finset.Icc (m + 1) n)
    (hMinv : opNorm (H.arakiM β m)⁻¹ ≤ Real.exp (Real.exp (9 * β0 * K))) :
    opNorm (H.quasiTerm β m ℓ) ≤ γ ^ ℓ := by
  have hK := H.two_le
  have hKr : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hK0 : (0 : ℝ) < K := by linarith
  simp only [Finset.mem_Icc] at hℓ
  set L := Real.log (1 / γ) with hL
  have hL0 : 0 < L := Real.log_pos (by rw [lt_div_iff₀ hγ0]; linarith)
  have hγL : 1 / γ = Real.exp L := by rw [hL, Real.exp_log (by positivity)]
  set C : ℝ := Real.exp 1 / γ with hCdef
  have hCexp : C = Real.exp (1 + L) := by
    rw [hCdef, Real.exp_add, ← hγL]; ring
  have hC1 : 1 ≤ C := by rw [hCexp]; exact Real.one_le_exp (by linarith)
  set t0 := (m + K - 1) / K with ht0
  -- basic estimates on m and t0
  have hmexp : Real.exp (2 * ((K : ℝ) * (5 + L)) * β0) ≤ m := by rw [hm]; exact Nat.le_ceil _
  have hKt0 : (m : ℝ) ≤ K * t0 := by
    have h1 := Nat.div_add_mod (m + K - 1) K
    have h2 := Nat.mod_lt (m + K - 1) (by omega : K > 0)
    have : m ≤ K * t0 := by
      rw [ht0]
      generalize K * ((m + K - 1) / K) = P at h1 ⊢
      omega
    exact_mod_cast this
  have ht0pos : (0 : ℝ) < t0 := by
    have : (0 : ℝ) < m := lt_of_lt_of_le (Real.exp_pos _) hmexp
    nlinarith
  have hlogt0 : 2 * ((K : ℝ) * (5 + L)) * β0 - Real.log K ≤ Real.log t0 := by
    have h1 : Real.exp (2 * ((K : ℝ) * (5 + L)) * β0) / K ≤ t0 := by
      rw [div_le_iff₀ hK0]; linarith
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_div (Real.exp_pos _).ne' hK0.ne', Real.log_exp] at h2
    exact h2
  have hlogK := log_le_div_e (K : ℝ) hK0
  have hbig : 5 * K + K * L ≤ 2 * ((K : ℝ) * (5 + L)) * β0 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hb0) (mul_nonneg hK0.le (by linarith : (0:ℝ) ≤ 5 + L))]
  -- η = e^8 condition
  have hCpow : C ^ (K - 1) = Real.exp (((K : ℝ) - 1) * (1 + L)) := by
    rw [hCexp, ← Real.exp_nat_mul]
    congr 1
    rw [Nat.cast_sub (by omega)]
    simp
  have hη : ∀ s : ℕ, t0 ≤ s → Real.exp 8 * C ^ (K - 1) ≤ (s : ℝ) := by
    intro s hs
    have hs' : (t0 : ℝ) ≤ s := by exact_mod_cast hs
    rw [hCpow, ← Real.exp_add]
    calc Real.exp (8 + ((K : ℝ) - 1) * (1 + L)) ≤ Real.exp (Real.log t0) := by
          apply Real.exp_le_exp.mpr
          have e1 : ((K : ℝ) - 1) * (1 + L) = K + K * L - 1 - L := by ring
          rw [e1]
          linarith
      _ = t0 := Real.exp_log ht0pos
      _ ≤ s := hs'
  -- the ratio bound
  set Θ := Real.exp (1 / Real.log (Real.exp 8)) * Real.log (Real.exp 8 + 1 / 2) /
    (Real.log (Real.exp 8) - Real.log (Real.log (Real.exp 8))) with hΘ
  have hΘle : Θ ≤ 1.6 := theta8_le
  have hΘ0 : 0 ≤ Θ := by
    rw [hΘ, Real.log_exp]
    have h8 : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
    have hl2 := Real.log_two_lt_d9
    have : 0 < 8 - Real.log 8 := by rw [h8]; linarith
    have : 0 ≤ Real.log (Real.exp 8 + 1 / 2) := Real.log_nonneg (by linarith [Real.add_one_le_exp (8:ℝ)])
    positivity
  have hratio : ∀ s : ℕ, t0 ≤ s →
      4 * β0 * Θ * ((K : ℝ) - 1) / Real.log ((s : ℝ) / C ^ (K - 1) + 1 / 2) ≤ 0.9 := by
    intro s hs
    have hs' : (t0 : ℝ) ≤ s := by exact_mod_cast hs
    have hCp : 0 < C ^ (K - 1) := by positivity
    have hQ : 10 * K * β0 - Real.log K - K + 1 ≤ Real.log ((s : ℝ) / C ^ (K - 1) + 1 / 2) := by
      have h1 : Real.log ((t0 : ℝ) / C ^ (K - 1)) ≤ Real.log ((s : ℝ) / C ^ (K - 1) + 1 / 2) := by
        apply Real.log_le_log (by positivity)
        have : (t0 : ℝ) / C ^ (K - 1) ≤ (s : ℝ) / C ^ (K - 1) := by gcongr
        linarith
      have hlogC : Real.log (C ^ (K - 1)) = ((K : ℝ) - 1) * (1 + L) := by
        rw [hCpow, Real.log_exp]
      rw [Real.log_div ht0pos.ne' hCp.ne', hlogC] at h1
      have hKL : 0 ≤ (K : ℝ) * L * (2 * β0 - 1) := mul_nonneg (mul_nonneg hK0.le hL0.le) (by linarith)
      have e1 : ((K : ℝ) - 1) * (1 + L) = K + K * L - 1 - L := by ring
      rw [e1] at h1
      nlinarith [hKL, hlogt0, h1, hL0]
    have hKβ : (K : ℝ) / 2 ≤ K * β0 := by nlinarith
    have hQpos : 0 < 10 * K * β0 - Real.log K - K + 1 := by nlinarith
    rw [div_le_iff₀ (by linarith)]
    have hΘle' : Θ ≤ 8 / 5 := by have := hΘle; norm_num at this ⊢; linarith
    have hK1 : (0 : ℝ) ≤ (K : ℝ) - 1 := by linarith
    have h1 : 4 * β0 * Θ * ((K : ℝ) - 1) ≤ 4 * β0 * (8 / 5) * ((K : ℝ) - 1) := by
      apply mul_le_mul_of_nonneg_right _ hK1
      apply mul_le_mul_of_nonneg_left hΘle' (by positivity)
    have h2 : 4 * β0 * (8 / 5) * ((K : ℝ) - 1) ≤ 9 / 10 * (10 * K * β0 - Real.log K - K + 1) := by
      nlinarith
    have h3 : (9 / 10 : ℝ) * (10 * K * β0 - Real.log K - K + 1) ≤
        9 / 10 * Real.log ((s : ℝ) / C ^ (K - 1) + 1 / 2) := by linarith
    have h4 : (0.9 : ℝ) = 9 / 10 := by norm_num
    rw [h4]
    linarith
  -- t0 is large
  have ht044 : 44 ≤ t0 := by
    have h1 : Real.exp (5 * K) ≤ Real.exp (2 * ((K : ℝ) * (5 + L)) * β0) :=
      Real.exp_le_exp.mpr (by linarith [hbig, mul_nonneg hK0.le hL0.le])
    have h2 := Real.pow_div_factorial_le_exp (5 * (K : ℝ)) (by positivity) 3
    have h3 : (44 : ℝ) * K ≤ (5 * (K : ℝ)) ^ 3 / (3 ! : ℝ) := by
      have hf : ((3 ! : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
      rw [hf]
      have hK2 : (4 : ℝ) ≤ (K : ℝ) ^ 2 := by nlinarith
      have hK3 : 4 * (K : ℝ) ≤ (K : ℝ) ^ 3 := by
        have : (K : ℝ) ^ 3 = K * K ^ 2 := by ring
        rw [this]; nlinarith
      have : (5 * (K : ℝ)) ^ 3 / 6 = 125 / 6 * (K : ℝ) ^ 3 := by ring
      rw [this]
      nlinarith
    have : (44 : ℝ) ≤ t0 := by nlinarith
    exact_mod_cast this
  -- the summand bound
  set A := Real.exp (Real.exp (9 * β0 * K)) * (γ / Real.exp 1) ^ ℓ with hA
  have hA0 : 0 ≤ A := by positivity
  set f : ℕ × ℕ → ℝ := fun p => A * ((if t0 ≤ p.1 then (0.9 : ℝ) ^ p.1 else 0) * (0.9 : ℝ) ^ p.2) with hf
  have hfs : HasSum f (A * (((0.9 : ℝ) ^ t0 * (1 - 0.9)⁻¹) * (1 - 0.9)⁻¹)) := by
    have h1 := hasSum_geom_shift (0.9 : ℝ) (by norm_num) (by norm_num) t0
    have h2 := hasSum_geometric_of_lt_one (r := (0.9 : ℝ)) (by norm_num) (by norm_num)
    have hs1 : Summable (fun p : ℕ × ℕ => (if t0 ≤ p.1 then (0.9 : ℝ) ^ p.1 else 0) * (0.9 : ℝ) ^ p.2) :=
      h1.summable.mul_of_nonneg h2.summable (fun t => by dsimp only; split_ifs <;> positivity)
        (fun t => by positivity)
    have h3 := h1.mul h2 hs1
    exact h3.mul_left A
  have hbound : ∀ p : ℕ × ℕ, opNorm (if (m + K - 1) / K ≤ p.1 then
      (β ^ (p.1 + p.2) / ((p.1)! * (p.2)! : ℝ)) • H.shellComm β m p.1 p.2 ℓ else 0) ≤ f p := by
    intro p
    obtain ⟨t, τ⟩ := p
    simp only [hf]
    by_cases ht : (m + K - 1) / K ≤ t
    · rw [if_pos ht, if_pos ht]
      have ht1 : 1 ≤ t := le_trans (by omega) ht
      have hr0 : 0 ≤ β ^ (t + τ) / ((t)! * (τ)! : ℝ) := by positivity
      rw [opNorm_rsmul _ hr0]
      have hsc := shellComm_bound H β m t τ ℓ ht1
      have hs : t0 ≤ t + τ := le_trans ht (by omega)
      have h73 := ThermalMPSChain.theorem_7_3 n K hK C (Real.exp 8) hC1
        (by linarith [Real.add_one_le_exp (8 : ℝ)]) (t + τ) (hη (t + τ) hs)
      have hP : C ^ ℓ * (growthCount K n (t + τ) ℓ : ℝ) ≤
          ((t + τ)! : ℝ) * (Θ * ((K : ℝ) - 1) / Real.log (((t + τ : ℕ) : ℝ) / C ^ (K - 1) + 1 / 2)) ^ (t + τ) := by
        refine le_trans ?_ h73
        exact Finset.single_le_sum (f := fun l => C ^ l * (growthCount K n (t + τ) l : ℝ))
          (fun l _ => by positivity) (Finset.mem_range.mpr (by omega))
      set Lg := Real.log (((t + τ : ℕ) : ℝ) / C ^ (K - 1) + 1 / 2) with hLg
      have hLg0 : 0 < Lg := by
        have := hratio (t + τ) hs
        have hQ : 0 < Real.log (((t + τ : ℕ) : ℝ) / C ^ (K - 1) + 1 / 2) := by
          apply Real.log_pos
          have : 1 ≤ ((t + τ : ℕ) : ℝ) / C ^ (K - 1) := by
            rw [le_div_iff₀ (by positivity)]
            have := hη (t + τ) hs
            nlinarith [Real.add_one_le_exp (8 : ℝ), pow_pos (lt_of_lt_of_le zero_lt_one hC1) (K - 1)]
          linarith
        exact hQ
      have hρ := hratio (t + τ) hs
      rw [← hLg] at hρ
      have hρ' : 4 * β0 * Θ * ((K : ℝ) - 1) / Lg ≤ 0.9 := hρ
      have hρ0 : 0 ≤ 4 * β0 * Θ * ((K : ℝ) - 1) / Lg := by
        have : (0 : ℝ) ≤ (K : ℝ) - 1 := by linarith
        positivity
      have hchoose : (((t + τ)! : ℝ) / ((t)! * (τ)! : ℝ)) ≤ 2 ^ (t + τ) := by
        have h1 := Nat.add_choose_mul_factorial_mul_factorial t τ
        have h2 := Nat.choose_le_two_pow (t + τ) τ
        have h1' : (((t + τ).choose τ : ℕ) : ℝ) * (t ! : ℝ) * (τ ! : ℝ) = ((t + τ)! : ℝ) := by
          exact_mod_cast h1
        rw [← h1', div_le_iff₀ (by positivity)]
        have h2' : (((t + τ).choose τ : ℕ) : ℝ) ≤ 2 ^ (t + τ) := by exact_mod_cast h2
        calc (((t + τ).choose τ : ℕ) : ℝ) * (t ! : ℝ) * (τ ! : ℝ)
            = (((t + τ).choose τ : ℕ) : ℝ) * ((t ! : ℝ) * (τ ! : ℝ)) := by ring
          _ ≤ 2 ^ (t + τ) * ((t ! : ℝ) * (τ ! : ℝ)) := by gcongr
      have hCℓ : (0 : ℝ) < C ^ ℓ := by positivity
      have hPle : (growthCount K n (t + τ) ℓ : ℝ) ≤ (γ / Real.exp 1) ^ ℓ *
          (((t + τ)! : ℝ) * (Θ * ((K : ℝ) - 1) / Lg) ^ (t + τ)) := by
        have hinv : (γ / Real.exp 1) ^ ℓ * C ^ ℓ = 1 := by
          rw [← mul_pow, hCdef]
          field_simp
          simp
        calc (growthCount K n (t + τ) ℓ : ℝ) = (γ / Real.exp 1) ^ ℓ * (C ^ ℓ * (growthCount K n (t + τ) ℓ : ℝ)) := by
              rw [← mul_assoc, hinv, one_mul]
          _ ≤ _ := by gcongr
      calc β ^ (t + τ) / ((t)! * (τ)! : ℝ) * opNorm (H.shellComm β m t τ ℓ)
          ≤ β ^ (t + τ) / ((t)! * (τ)! : ℝ) * (Real.exp (Real.exp (9 * β0 * K)) *
              (2 ^ (t + τ) * ((γ / Real.exp 1) ^ ℓ *
                (((t + τ)! : ℝ) * (Θ * ((K : ℝ) - 1) / Lg) ^ (t + τ))))) := by
            gcongr
            calc opNorm (H.shellComm β m t τ ℓ)
                ≤ opNorm (H.arakiM β m)⁻¹ * (2 ^ (t + τ) * (growthCount K n (t + τ) ℓ : ℝ)) := hsc
              _ ≤ _ := by gcongr
        _ = A * ((((t + τ)! : ℝ) / ((t)! * (τ)! : ℝ)) * (2 * β * (Θ * ((K : ℝ) - 1)) / Lg) ^ (t + τ)) := by
            rw [hA]
            have hf1 : ((t)! : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero t
            have hf2 : ((τ)! : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero τ
            have hLg' : Lg ≠ 0 := hLg0.ne'
            have he1 : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
            rw [div_pow, div_pow, div_pow, mul_pow, mul_pow, mul_pow, mul_pow]
            field_simp
        _ ≤ A * (2 ^ (t + τ) * (2 * β * (Θ * ((K : ℝ) - 1)) / Lg) ^ (t + τ)) := by
            have hK1 : (0 : ℝ) ≤ (K : ℝ) - 1 := by linarith
            have hb0 : 0 ≤ (2 * β * (Θ * ((K : ℝ) - 1)) / Lg) :=
              div_nonneg (mul_nonneg (by positivity) (mul_nonneg hΘ0 hK1)) hLg0.le
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hchoose (pow_nonneg hb0 _)) hA0
        _ = A * ((4 * β * Θ * ((K : ℝ) - 1) / Lg) ^ (t + τ)) := by
            rw [← mul_pow]
            congr 2
            ring
        _ ≤ A * ((4 * β0 * Θ * ((K : ℝ) - 1) / Lg) ^ (t + τ)) := by
            have hK1 : (0 : ℝ) ≤ (K : ℝ) - 1 := by linarith
            apply mul_le_mul_of_nonneg_left _ hA0
            apply pow_le_pow_left₀ (by positivity)
            apply div_le_div_of_nonneg_right _ hLg0.le
            have : 0 ≤ Θ * ((K : ℝ) - 1) := mul_nonneg hΘ0 hK1
            nlinarith
        _ ≤ A * ((0.9 : ℝ) ^ (t + τ)) := by gcongr
        _ = A * ((0.9 : ℝ) ^ t * (0.9 : ℝ) ^ τ) := by rw [pow_add]
    · rw [if_neg ht, if_neg ht]
      simp only [zero_mul, mul_zero]
      unfold opNorm
      simp
  -- conclude
  have hq : HasSum (fun p : ℕ × ℕ => if (m + K - 1) / K ≤ p.1 then
      (β ^ (p.1 + p.2) / ((p.1)! * (p.2)! : ℝ)) • H.shellComm β m p.1 p.2 ℓ else 0)
      (H.quasiTerm β m ℓ) := (g_summable H β m ℓ).hasSum
  have hle := opNorm_hasSum_le2 _ _ hq f _ hfs hbound
  refine le_trans hle ?_
  -- numerics
  have h09 : (0.9 : ℝ) ^ t0 ≤ (0.9 : ℝ) ^ 44 := pow_le_pow_of_le_one (by norm_num) (by norm_num) ht044
  have h0944 : (0.9 : ℝ) ^ 44 ≤ 0.01 := by norm_num
  have hexpℓ : Real.exp (Real.exp (9 * β0 * K)) * (1 / Real.exp 1) ^ ℓ ≤ 1 := by
    rw [one_div, inv_pow, ← Real.exp_nat_mul, mul_one, ← Real.exp_neg, ← Real.exp_add]
    apply Real.exp_le_one_iff.mpr
    have h1 : Real.exp (9 * β0 * K) ≤ Real.exp (2 * ((K : ℝ) * (5 + L)) * β0) :=
      Real.exp_le_exp.mpr (by
        nlinarith [mul_nonneg hK0.le (by linarith : (0:ℝ) ≤ β0),
          mul_nonneg (mul_nonneg hK0.le hL0.le) (by linarith : (0:ℝ) ≤ β0)])
    have h2 : (m : ℝ) + 1 ≤ ℓ := by exact_mod_cast hℓ.1
    linarith
  have hγe : (γ / Real.exp 1) ^ ℓ = γ ^ ℓ * (1 / Real.exp 1) ^ ℓ := by
    rw [← mul_pow]; congr 1; ring
  rw [hA, hγe]
  have hγℓ : 0 ≤ γ ^ ℓ := by positivity
  have hX : 0 ≤ Real.exp (Real.exp (9 * β0 * K)) * (1 / Real.exp 1) ^ ℓ := by positivity
  calc Real.exp (Real.exp (9 * β0 * K)) * (γ ^ ℓ * (1 / Real.exp 1) ^ ℓ) *
        ((0.9 : ℝ) ^ t0 * (1 - 0.9)⁻¹ * (1 - 0.9)⁻¹)
      = γ ^ ℓ * (Real.exp (Real.exp (9 * β0 * K)) * (1 / Real.exp 1) ^ ℓ) *
          ((0.9 : ℝ) ^ t0 * 100) := by norm_num; ring
    _ ≤ γ ^ ℓ * 1 * (0.01 * 100) := by
        gcongr
        linarith
    _ = γ ^ ℓ := by norm_num


end gen81

end L82Aux


set_option maxHeartbeats 4000000 in
open L82Aux in
/-- **Theorem 8.1 (Entanglement bulk decomposition).** arXiv:2602.13386v2, Theorem 8.1, p. 20.

For every geometrically `K`-local Hamiltonian `H` on a chain of `n ≥ 1` qubits, every
`0 < γ < 1` and every `0 ≤ β < ∞`: with `c_γ = K(5 + log(1/γ))` and
`m = ⌈exp(max{2β, 1} c_γ)⌉`, there are `M` supported on the first `m` sites and a quasilocal
perturbation of the identity `X` with decay `γ` (Definition 5.2) such that
`e^{-βH} = M · e^{-β(H - H₁)} · X`. -/
theorem solution (n K : ℕ) (hn : 1 ≤ n) (H : KLocalLine n K) (γ : ℝ) (hγ0 : 0 < γ)
    (hγ1 : γ < 1) (β : ℝ) (hβ : 0 ≤ β) :
    ∃ M X : Op n,
      IsSupportedOn M
          (prefixSet n ⌈Real.exp (max (2 * β) 1 * ((K : ℝ) * (5 + Real.log (1 / γ))))⌉₊) ∧
        IsQuasilocalPerturbation γ X ∧
        expNeg β H.ham = M * expNeg β H.hamRest * X := by
  set β0 := max β (1 / 2) with hβ0def
  have hββ0 : β ≤ β0 := le_max_left _ _
  have hb0 : 1 / 2 ≤ β0 := le_max_right _ _
  have hmeq : ⌈Real.exp (max (2 * β) 1 * ((K : ℝ) * (5 + Real.log (1 / γ))))⌉₊ =
      ⌈Real.exp (2 * ((K : ℝ) * (5 + Real.log (1 / γ))) * β0)⌉₊ := by
    congr 2
    have : max (2 * β) 1 = 2 * β0 := by
      rw [hβ0def]
      rcases le_total β (1 / 2) with h | h
      · rw [max_eq_right (by linarith), max_eq_right h]; norm_num
      · rw [max_eq_left (by linarith), max_eq_left h]
    rw [this]; ring
  rw [hmeq]
  set m := ⌈Real.exp (2 * ((K : ℝ) * (5 + Real.log (1 / γ))) * β0)⌉₊ with hm
  have hK := H.two_le
  have hKm : K ≤ m := by
    have hL : 0 ≤ Real.log (1 / γ) := by
      apply Real.log_nonneg
      rw [le_div_iff₀ hγ0]
      linarith
    have hx : (K : ℝ) ≤ 2 * ((K : ℝ) * (5 + Real.log (1 / γ))) * β0 := by
      have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
      nlinarith [mul_nonneg hK0 hL]
    have h1 := Real.add_one_le_exp (2 * ((K : ℝ) * (5 + Real.log (1 / γ))) * β0)
    have h2 := Nat.le_ceil (Real.exp (2 * ((K : ℝ) * (5 + Real.log (1 / γ))) * β0))
    have h3 : (K : ℝ) ≤ (m : ℝ) := by rw [hm]; linarith
    exact_mod_cast h3
  have hMdet : IsUnit (H.arakiM β m).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp ((Matrix.isUnit_exp _).mul (Matrix.isUnit_exp _))
  have hE2 : expNeg (-β) H.hamRest * expNeg β H.hamRest = 1 := by
    unfold expNeg
    have : (-((-β : ℝ) : ℂ)) • H.hamRest = -((-(β : ℂ)) • H.hamRest) := by
      simp [neg_smul]
    rw [this, Matrix.exp_neg]
    exact Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.isUnit_exp ((-(β : ℂ)) • H.hamRest)))
  have hE2' : expNeg β H.hamRest * expNeg (-β) H.hamRest = 1 := by
    unfold expNeg
    have : (-((-β : ℝ) : ℂ)) • H.hamRest = -((-(β : ℂ)) • H.hamRest) := by
      simp [neg_smul]
    rw [this, Matrix.exp_neg]
    exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.isUnit_exp ((-(β : ℂ)) • H.hamRest)))
  have hres : H.araki β = H.arakiM β m * (1 + H.arakiResidual β m) := by
    unfold KLocalLine.arakiResidual
    rw [add_sub_cancel, Matrix.mul_nonsing_inv_cancel_left _ _ hMdet]
  have hX : expNeg (-β) H.hamRest * (1 + H.arakiResidual β m) * expNeg β H.hamRest =
      expNeg (-β) (H.hamPrefix n - H.hamFirst) * (H.arakiM β m)⁻¹ * expNeg β (H.hamPrefix n) := by
    unfold KLocalLine.arakiResidual KLocalLine.araki
    rw [hamPrefix_ge H n le_rfl, add_sub_cancel]
    have hR : H.hamRest = H.ham - H.hamFirst := rfl
    rw [← hR]
    calc expNeg (-β) H.hamRest * ((H.arakiM β m)⁻¹ * (expNeg β H.ham * expNeg (-β) H.hamRest)) *
          expNeg β H.hamRest
        = expNeg (-β) H.hamRest * (H.arakiM β m)⁻¹ * expNeg β H.ham *
            (expNeg (-β) H.hamRest * expNeg β H.hamRest) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hE2, Matrix.mul_one]
  have hident : expNeg (-β) H.hamRest * (1 + H.arakiResidual β m) * expNeg β H.hamRest =
      1 + ∑ ℓ ∈ Finset.Icc (m + 1) n, H.quasiTerm β m ℓ := by
    rw [hX]
    by_cases hmn : m ≤ n
    · exact claim H β m n hKm hmn le_rfl
    · push Not at hmn
      rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, add_zero]
      have := part1 H β m
      rwa [hamPrefix_ge H m hmn.le, ← hamPrefix_ge H n le_rfl] at this
  have hquasi : ∀ ℓ ∈ Finset.Icc (m + 1) n,
      IsSupportedOn (H.quasiTerm β m ℓ) (prefixSet n ℓ) ∧ opNorm (H.quasiTerm β m ℓ) ≤ γ ^ ℓ := by
    intro ℓ hℓ
    have hℓ' := hℓ
    simp only [Finset.mem_Icc] at hℓ'
    have hmn : m ≤ n := by omega
    have hMinv : opNorm (H.arakiM β m)⁻¹ ≤ Real.exp (Real.exp (9 * β0 * K)) := by
      have hinv : (H.arakiM β m)⁻¹ = NormedSpace.exp ((-(β : ℂ)) • (H.hamPrefix m - H.hamFirst)) *
          NormedSpace.exp ((β : ℂ) • H.hamPrefix m) := by
        rw [arakiM_inv_eq]
        congr 2
        · rw [← neg_smul]; congr 1; push_cast; ring
        · rw [← neg_smul]; congr 1; ring
      rw [hinv]
      exact araki_norm_bound2 hK β β0 hβ hββ0 hb0 m hmn _ (fun t ℓ => termR H t ℓ)
        (serR H β m hKm hmn) (fun t ℓ => termR_norm H t ℓ)
    refine ⟨?_, quasi_norm2 H β β0 hβ hββ0 hb0 γ hγ0 hγ1 m hm ℓ hℓ hMinv⟩
    have hclosed : IsClosed ((suppSub (prefixSet n ℓ) : Subalgebra ℂ (Op n)) : Set (Op n)) :=
      (Subalgebra.toSubmodule (suppSub (prefixSet n ℓ))).closed_of_finiteDimensional
    have hmem : ∀ p : ℕ × ℕ, (if (m + K - 1) / K ≤ p.1 then
        (β ^ (p.1 + p.2) / ((p.1)! * (p.2)! : ℝ)) • H.shellComm β m p.1 p.2 ℓ else 0) ∈
        suppSub (prefixSet n ℓ) := by
      intro p
      split_ifs
      · show IsSupportedOn _ _
        rw [← algebraMap_smul ℂ]
        apply supp_smul
        unfold KLocalLine.shellComm
        apply supp_sum
        intro lam hlam
        simp only [Finset.mem_Icc] at hlam
        apply supp_sum
        intro i hi
        unfold KLocalLine.commChain
        apply commChain_supp H ℓ
        · intro j hj
          rw [List.mem_ofFn] at hj
          obtain ⟨s, rfl⟩ := hj
          simp only [KLocalLine.contSeqs, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          refine ⟨?_, ?_⟩
          · simp only [Finset.mem_Icc]; have := (i s).isLt; omega
          · have hsub : edgeSites K ((i s).val + 1) ⊆ Finset.Icc 1 ℓ := by
              rw [← hi.2.2]
              intro v hv
              exact Finset.mem_union_right _
                (Finset.subset_biUnion_of_mem (fun r => edgeSites K ((i r).val + 1))
                  (Finset.mem_univ s) hv)
            have hmem : (i s).val + 1 + K - 1 ∈ edgeSites K ((i s).val + 1) := by
              simp only [edgeSites, Finset.mem_Icc]; omega
            have := hsub hmem
            simp only [Finset.mem_Icc] at this
            omega
        · apply supp_mono (shellTerm_supp H β m p.1 lam hKm (by omega))
          intro v hv
          simp only [prefixSet, siteSet, Set.mem_setOf_eq] at hv ⊢
          omega
      · exact (suppSub (prefixSet n ℓ)).zero_mem
    exact tsum_mem hclosed hmem
  refine ⟨H.arakiM β m, expNeg (-β) H.hamRest * (1 + H.arakiResidual β m) * expNeg β H.hamRest,
    ?_, ?_, ?_⟩
  · unfold KLocalLine.arakiM expNeg
    have hA := hamPrefix_supp H m
    have hB := supp_sub hA (hamFirst_supp H m hKm)
    exact supp_mul (supp_exp _ _ (supp_smul _ hA)) (supp_exp _ _ (supp_smul _ hB))
  · refine ⟨hγ1, fun j => if m < j then H.quasiTerm β m j else 0, fun j hj => ?_, ?_⟩
    · by_cases hj' : m < j
      · simp only [if_pos hj']
        exact hquasi j (by simp only [Finset.mem_Icc] at hj ⊢; omega)
      · simp only [if_neg hj']
        refine ⟨supp_zero _, ?_⟩
        have : opNorm (0 : Op n) = 0 := by unfold opNorm; simp
        rw [this]
        positivity
    · rw [hident]
      congr 1
      rw [← Finset.sum_filter]
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext j
      simp only [Finset.mem_Icc, Finset.mem_filter]
      omega
  · have hara : H.araki β = expNeg β H.ham * expNeg (-β) H.hamRest := rfl
    calc expNeg β H.ham = expNeg β H.ham * (expNeg (-β) H.hamRest * expNeg β H.hamRest) := by
          rw [hE2, Matrix.mul_one]
      _ = H.araki β * expNeg β H.hamRest := by rw [hara, Matrix.mul_assoc]
      _ = H.arakiM β m * (1 + H.arakiResidual β m) * expNeg β H.hamRest := by rw [hres]
      _ = H.arakiM β m * (expNeg β H.hamRest * expNeg (-β) H.hamRest) *
            (1 + H.arakiResidual β m) * expNeg β H.hamRest := by rw [hE2', Matrix.mul_one]
      _ = H.arakiM β m * expNeg β H.hamRest *
            (expNeg (-β) H.hamRest * (1 + H.arakiResidual β m) * expNeg β H.hamRest) := by
          simp only [Matrix.mul_assoc]
