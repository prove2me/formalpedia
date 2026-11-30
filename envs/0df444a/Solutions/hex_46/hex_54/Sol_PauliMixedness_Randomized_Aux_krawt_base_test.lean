-- Prove2me | solution 1 for PauliMixedness.Randomized.Aux.krawt_base_test
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:55:05.343138+00:00
-- url     : https://prove2.me/submissions/99d43354-0f44-4ba0-9cbf-8883c0541ccf

import Theorems.hex_ce.hex_47.Thm_PauliMixedness_Randomized_Aux_krawtchouk_chi
import Theorems.hex_b2.hex_7b.Thm_PauliMixedness_Randomized_Aux_fourierCoeff_eq_sum

open PauliMixedness.Randomized
open scoped BigOperators

noncomputable section
namespace PMAux.KB

variable {N : ℕ}

lemma sign_sq (b : ZMod 2) : sign b * sign b = 1 := by
  unfold sign; rw [← pow_add, ← two_mul, pow_mul]; norm_num

lemma chi_eq (S : Finset (Fin N)) (x : Cube N) :
    chi S x = ∏ j, if j ∈ S then sign (x j) else 1 := by
  unfold chi; rw [Finset.prod_ite_mem, Finset.univ_inter]

lemma chi_mul (S T : Finset (Fin N)) (x : Cube N) :
    chi S x * chi T x = chi (symmDiff S T) x := by
  rw [chi_eq, chi_eq, chi_eq, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  by_cases hS : j ∈ S <;> by_cases hT : j ∈ T <;> simp [hS, hT, Finset.mem_symmDiff, sign_sq]

lemma chi_empty (x : Cube N) : chi ∅ x = 1 := by simp [chi]

lemma sum_sign : ∑ b : ZMod 2, sign b = 0 := by
  have hu : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [hu, Finset.sum_pair (by decide)]
  unfold sign
  rw [show (0 : ZMod 2).val = 0 from rfl, show (1 : ZMod 2).val = 1 from rfl]; norm_num

lemma sum_chi (S : Finset (Fin N)) (hS : S ≠ ∅) : ∑ x : Cube N, chi S x = 0 := by
  obtain ⟨j0, hj0⟩ := Finset.nonempty_iff_ne_empty.mpr hS
  simp_rw [chi_eq]
  rw [← Fintype.prod_sum (fun j b => if j ∈ S then sign b else 1)]
  exact Finset.prod_eq_zero (Finset.mem_univ j0) (by simp [hj0, sum_sign])

lemma mass_nonneg (p : PMF (Cube N)) (x : Cube N) : 0 ≤ mass p x := ENNReal.toReal_nonneg

lemma mass_sum (p : PMF (Cube N)) : ∑ x, mass p x = 1 := by
  unfold mass
  rw [← ENNReal.toReal_sum (fun x _ => PMF.apply_ne_top p x)]
  have h : ∑ x, p x = 1 := by rw [← PMF.tsum_coe p, tsum_fintype]
  rw [h]; simp

def aa (p : PMF (Cube N)) (S : Finset (Fin N)) : ℝ := ∑ x, mass p x * chi S x

lemma aa_empty (p : PMF (Cube N)) : aa p ∅ = 1 := by simp [aa, chi_empty, mass_sum]

lemma aa_uniform (S : Finset (Fin N)) (hS : S ≠ ∅) : aa (cubeUniform N) S = 0 := by
  unfold aa
  have hm : ∀ x, mass (cubeUniform N) x = ((Fintype.card (Cube N) : ℝ))⁻¹ := by
    intro x; simp [mass, cubeUniform, PMF.uniformOfFintype_apply, ENNReal.toReal_inv]
  simp_rw [hm, ← Finset.mul_sum, sum_chi S hS, mul_zero]

def mu {m : ℕ} (p : PMF (Cube N)) (X : Fin m → Cube N) : ℝ := ∏ a, mass p (X a)

lemma mu_nonneg {m : ℕ} (p : PMF (Cube N)) (X : Fin m → Cube N) : 0 ≤ mu p X :=
  Finset.prod_nonneg (fun a _ => mass_nonneg p (X a))

def EE (m : ℕ) (p : PMF (Cube N)) (g : (Fin m → Cube N) → ℝ) : ℝ := ∑ X, mu p X * g X

lemma EE_prodf (m : ℕ) (p : PMF (Cube N)) (f : Fin m → Cube N → ℝ) :
    EE m p (fun X => ∏ a, f a (X a)) = ∏ a, ∑ x, mass p x * f a x := by
  rw [Fintype.prod_sum (fun a x => mass p x * f a x)]
  unfold EE mu
  refine Finset.sum_congr rfl (fun X _ => ?_)
  rw [Finset.prod_mul_distrib]

lemma EE_one (m : ℕ) (p : PMF (Cube N)) : EE m p (fun _ => 1) = 1 := by
  have := EE_prodf m p (fun _ _ => 1)
  simp only [Finset.prod_const_one, mul_one, mass_sum] at this
  exact this

lemma EE_single (m : ℕ) (p : PMF (Cube N)) (a : Fin m) (g : Cube N → ℝ) :
    EE m p (fun X => g (X a)) = ∑ x, mass p x * g x := by
  have key := EE_prodf m p (fun c x => if c = a then g x else 1)
  have e1 : (fun X : Fin m → Cube N => ∏ c, (if c = a then g (X c) else 1)) =
      fun X => g (X a) := by
    funext X; rw [Finset.prod_ite_eq']; simp
  rw [e1] at key; rw [key]
  have e2 : ∀ c, ∑ x, mass p x * (if c = a then g x else 1) =
      (if c = a then ∑ x, mass p x * g x else 1) := by
    intro c; by_cases hca : c = a <;> simp [hca, mass_sum]
  simp_rw [e2]; rw [Finset.prod_ite_eq']; simp

lemma EE_two (m : ℕ) (p : PMF (Cube N)) (a b : Fin m) (hab : a ≠ b) (g h : Cube N → ℝ) :
    EE m p (fun X => g (X a) * h (X b)) = (∑ x, mass p x * g x) * (∑ x, mass p x * h x) := by
  have key := EE_prodf m p (fun c x => (if c = a then g x else 1) * (if c = b then h x else 1))
  have e1 : (fun X : Fin m → Cube N =>
      ∏ c, (if c = a then g (X c) else 1) * (if c = b then h (X c) else 1)) =
      fun X => g (X a) * h (X b) := by
    funext X; rw [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.prod_ite_eq']; simp
  rw [e1] at key; rw [key]
  have e2 : ∀ c, ∑ x, mass p x * ((if c = a then g x else 1) * (if c = b then h x else 1)) =
      (if c = a then ∑ x, mass p x * g x else 1) * (if c = b then ∑ x, mass p x * h x else 1) := by
    intro c
    by_cases hca : c = a
    · have hcb : c ≠ b := hca ▸ hab
      simp [hca, hcb, hab, mass_sum]
    · by_cases hcb : c = b
      · simp [hca, hcb, Ne.symm hab, mass_sum]
      · simp [hca, hcb, mass_sum]
  simp_rw [e2]; rw [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.prod_ite_eq']; simp

lemma EE_add (m : ℕ) (p : PMF (Cube N)) (f g : (Fin m → Cube N) → ℝ) :
    EE m p (fun X => f X + g X) = EE m p f + EE m p g := by
  simp only [EE, mul_add, Finset.sum_add_distrib]

lemma EE_smul (m : ℕ) (p : PMF (Cube N)) (c : ℝ) (f : (Fin m → Cube N) → ℝ) :
    EE m p (fun X => c * f X) = c * EE m p f := by
  simp only [EE, Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)

lemma EE_sum (m : ℕ) (p : PMF (Cube N)) {ι : Type*} (s : Finset ι)
    (f : ι → (Fin m → Cube N) → ℝ) :
    EE m p (fun X => ∑ i ∈ s, f i X) = ∑ i ∈ s, EE m p (f i) := by
  simp only [EE, Finset.mul_sum]; exact Finset.sum_comm

def AA (m : ℕ) (S : Finset (Fin N)) (X : Fin m → Cube N) : ℝ := (m : ℝ)⁻¹ * ∑ a, chi S (X a)

lemma EE_AA (m : ℕ) (hm : 0 < m) (p : PMF (Cube N)) (S : Finset (Fin N)) :
    EE m p (AA m S) = aa p S := by
  show EE m p (fun X => (m : ℝ)⁻¹ * ∑ a, chi S (X a)) = _
  rw [EE_smul, EE_sum]
  simp_rw [EE_single]
  have hm' : (m : ℝ) ≠ 0 := by positivity
  simp [aa]; field_simp

lemma EE_AA2 (m : ℕ) (hm : 0 < m) (p : PMF (Cube N)) (S T : Finset (Fin N)) :
    EE m p (fun X => AA m S X * AA m T X) =
      (1 - 1 / (m : ℝ)) * (aa p S * aa p T) + aa p (symmDiff S T) / m := by
  have e1 : (fun X => AA m S X * AA m T X) =
      fun X => ((m : ℝ)^2)⁻¹ * ∑ a, ∑ b, chi S (X a) * chi T (X b) := by
    funext X; unfold AA; rw [← Finset.sum_mul_sum]; ring
  rw [e1, EE_smul, EE_sum]
  simp_rw [EE_sum]
  have e2 : ∀ a b : Fin m, EE m p (fun X => chi S (X a) * chi T (X b)) =
      aa p S * aa p T + (if a = b then aa p (symmDiff S T) - aa p S * aa p T else 0) := by
    intro a b
    by_cases hab : a = b
    · subst hab; simp only [chi_mul, EE_single, if_true]; simp [aa]
    · rw [EE_two m p a b hab, if_neg hab]; simp [aa]
  simp_rw [e2, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hm' : (m : ℝ) ≠ 0 := by positivity
  field_simp; ring

def E2 (m : ℕ) (p : PMF (Cube N)) (g : (Fin m → Cube N) → (Fin m → Cube N) → ℝ) : ℝ :=
  ∑ X, ∑ Y, mu p X * mu p Y * g X Y

lemma E2_mul (m : ℕ) (p : PMF (Cube N)) (f h : (Fin m → Cube N) → ℝ) :
    E2 m p (fun X Y => f X * h Y) = EE m p f * EE m p h := by
  unfold E2 EE; rw [Finset.sum_mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))

lemma E2_add (m : ℕ) (p : PMF (Cube N)) (f g : (Fin m → Cube N) → (Fin m → Cube N) → ℝ) :
    E2 m p (fun X Y => f X Y + g X Y) = E2 m p f + E2 m p g := by
  simp only [E2, mul_add, Finset.sum_add_distrib]

lemma E2_smul (m : ℕ) (p : PMF (Cube N)) (c : ℝ)
    (f : (Fin m → Cube N) → (Fin m → Cube N) → ℝ) :
    E2 m p (fun X Y => c * f X Y) = c * E2 m p f := by
  simp only [E2, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))

lemma E2_sum (m : ℕ) (p : PMF (Cube N)) {ι : Type*} (s : Finset ι)
    (f : ι → (Fin m → Cube N) → (Fin m → Cube N) → ℝ) :
    E2 m p (fun X Y => ∑ i ∈ s, f i X Y) = ∑ i ∈ s, E2 m p (f i) := by
  simp only [E2, Finset.mul_sum]
  exact (Finset.sum_congr rfl (fun X _ => Finset.sum_comm)).trans Finset.sum_comm

lemma E2_one (m : ℕ) (p : PMF (Cube N)) : E2 m p (fun _ _ => 1) = 1 := by
  have := E2_mul m p (fun _ => 1) (fun _ => 1)
  simp only [mul_one, EE_one] at this
  exact this

lemma E2_mono (m : ℕ) (p : PMF (Cube N)) (f g : (Fin m → Cube N) → (Fin m → Cube N) → ℝ)
    (h : ∀ X Y, f X Y ≤ g X Y) : E2 m p f ≤ E2 m p g := by
  unfold E2
  exact Finset.sum_le_sum (fun X _ => Finset.sum_le_sum (fun Y _ =>
    mul_le_mul_of_nonneg_left (h X Y) (mul_nonneg (mu_nonneg p X) (mu_nonneg p Y))))

def W (m k : ℕ) (X Y : Fin m → Cube N) : ℝ :=
  ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard k, AA m S X * AA m S Y

lemma stat_eq (m k : ℕ) (X Y : Fin m → Cube N) : krawtStatistic k X Y = W m k X Y := by
  unfold krawtStatistic W AA
  simp_rw [PauliMixedness.Randomized.Aux.krawtchouk_chi]
  have h1 : ∀ S : Finset (Fin N), (((m : ℝ))⁻¹ * ∑ a, chi S (X a)) * ((m : ℝ)⁻¹ * ∑ b, chi S (Y b))
      = ((m : ℝ)^2)⁻¹ * ∑ a, ∑ b, chi S (X a) * chi S (Y b) := by
    intro S; rw [← Finset.sum_mul_sum]; ring
  rw [Finset.sum_congr rfl (fun S _ => h1 S), ← Finset.mul_sum]
  congr 1
  symm; rw [Finset.sum_comm]; exact Finset.sum_congr rfl (fun a _ => Finset.sum_comm)

def Ek (p : PMF (Cube N)) (k : ℕ) : ℝ :=
  ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard k, aa p S ^ 2

lemma E2_W (m k : ℕ) (hm : 0 < m) (p : PMF (Cube N)) : E2 m p (W m k) = Ek p k := by
  show E2 m p (fun X Y => ∑ S ∈ _, AA m S X * AA m S Y) = _
  rw [E2_sum]
  simp_rw [E2_mul, EE_AA m hm]
  simp [Ek, sq]

lemma E2_W2 (m k : ℕ) (p : PMF (Cube N)) :
    E2 m p (fun X Y => W m k X Y ^ 2) =
      ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard k,
        ∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard k,
          EE m p (fun X => AA m S X * AA m T X) ^ 2 := by
  have e : (fun X Y => W m k X Y ^ 2) = fun X Y =>
      ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard k,
        ∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard k,
          (AA m S X * AA m T X) * (AA m S Y * AA m T Y) := by
    funext X Y; unfold W; rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
  rw [e, E2_sum]
  simp_rw [E2_sum, E2_mul, sq]

lemma var_eq (m k : ℕ) (hm : 0 < m) (p : PMF (Cube N)) :
    E2 m p (fun X Y => (W m k X Y - Ek p k) ^ 2) =
      (∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard k,
        ∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard k,
          EE m p (fun X => AA m S X * AA m T X) ^ 2) - Ek p k ^ 2 := by
  have e : (fun (X Y : Fin m → Cube N) => (W m k X Y - Ek p k) ^ 2) = fun X Y =>
      (W m k X Y ^ 2 + (-2 * Ek p k) * W m k X Y) + Ek p k ^ 2 * 1 := by
    funext X Y; ring
  rw [e, E2_add, E2_add, E2_smul, E2_smul, E2_one, E2_W2, E2_W m k hm]
  ring

lemma sq_split (θ u y η : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hη : 0 < η) :
    (θ * u + y) ^ 2 ≤ (1 + η) * u ^ 2 + (1 + 1 / η) * y ^ 2 := by
  have h1 : 0 ≤ (η * (θ * u) - y) ^ 2 / η := div_nonneg (sq_nonneg _) hη.le
  have h2 : (η * (θ * u) - y) ^ 2 / η = η * (θ * u) ^ 2 - 2 * (θ * u) * y + y ^ 2 / η := by
    field_simp; ring
  have h3 : (θ * u) ^ 2 ≤ u ^ 2 := by
    rw [mul_pow]; exact mul_le_of_le_one_left (sq_nonneg u) (by nlinarith)
  have h4 : η * (θ * u) ^ 2 ≤ η * u ^ 2 := mul_le_mul_of_nonneg_left h3 hη.le
  have h5 : (1 + 1 / η) * y ^ 2 = y ^ 2 + y ^ 2 / η := by ring
  nlinarith

lemma count_bound (k : ℕ) (f : Finset (Fin N) → ℝ) (hf : ∀ U, 0 ≤ f U) :
    ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard k,
      ∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard k, f (symmDiff S T) ≤
      (N.choose k : ℝ) * ∑ U, f U := by
  have h1 : ∀ S : Finset (Fin N),
      ∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard k, f (symmDiff S T) ≤
        ∑ U, f U := by
    intro S
    have hinj : Set.InjOn (fun T => symmDiff S T)
        ((Finset.univ : Finset (Fin N)).powersetCard k : Set (Finset (Fin N))) := by
      intro T1 _ T2 _ h
      have := congrArg (fun U => symmDiff S U) h
      simpa [symmDiff_symmDiff_cancel_left] using this
    rw [← Finset.sum_image (f := f) hinj]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun U _ _ => hf U)
  calc _ ≤ ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard k, ∑ U, f U :=
        Finset.sum_le_sum (fun S _ => h1 S)
    _ = _ := by
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]

lemma var_bound (m k : ℕ) (hm : 0 < m) (p : PMF (Cube N)) (η : ℝ) (hη : 0 < η) :
    E2 m p (fun X Y => (W m k X Y - Ek p k) ^ 2) ≤
      η * Ek p k ^ 2 + (1 + 1 / η) / (m : ℝ) ^ 2 * ((N.choose k : ℝ) * ∑ U, aa p U ^ 2) := by
  rw [var_eq m k hm p]
  simp_rw [EE_AA2 m hm p]
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hθ0 : 0 ≤ 1 - 1 / (m : ℝ) := by
    rw [sub_nonneg, div_le_one hm']; exact_mod_cast hm
  have hθ1 : 1 - 1 / (m : ℝ) ≤ 1 := by
    have : 0 ≤ 1 / (m : ℝ) := by positivity
    linarith
  have hterm : ∀ S T : Finset (Fin N),
      ((1 - 1 / (m : ℝ)) * (aa p S * aa p T) + aa p (symmDiff S T) / m) ^ 2 ≤
        (1 + η) * (aa p S ^ 2 * aa p T ^ 2) +
          (1 + 1 / η) / (m : ℝ) ^ 2 * aa p (symmDiff S T) ^ 2 := by
    intro S T
    have := sq_split _ (aa p S * aa p T) (aa p (symmDiff S T) / m) η hθ0 hθ1 hη
    rw [mul_pow, div_pow] at this
    calc _ ≤ _ := this
      _ = _ := by ring
  have hsum := Finset.sum_le_sum (fun S (_ : S ∈ (Finset.univ : Finset (Fin N)).powersetCard k) =>
    Finset.sum_le_sum (fun T (_ : T ∈ (Finset.univ : Finset (Fin N)).powersetCard k) =>
      hterm S T))
  have hsplit : ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard k,
      ∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard k,
        ((1 + η) * (aa p S ^ 2 * aa p T ^ 2) +
          (1 + 1 / η) / (m : ℝ) ^ 2 * aa p (symmDiff S T) ^ 2) =
      (1 + η) * (∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard k,
        ∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard k, aa p S ^ 2 * aa p T ^ 2) +
      (1 + 1 / η) / (m : ℝ) ^ 2 * (∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard k,
        ∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard k, aa p (symmDiff S T) ^ 2) := by
    simp only [Finset.sum_add_distrib, Finset.mul_sum]
  rw [hsplit] at hsum
  have hEk : ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard k,
      ∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard k, aa p S ^ 2 * aa p T ^ 2 =
      Ek p k ^ 2 := by
    rw [Ek, sq (∑ S ∈ _, _), Finset.sum_mul_sum]
  have hcnt := count_bound k (fun U => aa p U ^ 2) (fun U => sq_nonneg _)
  have hc0 : 0 ≤ (1 + 1 / η) / (m : ℝ) ^ 2 := by positivity
  have := mul_le_mul_of_nonneg_left hcnt hc0
  rw [hEk] at hsum
  beta_reduce at this
  nlinarith

lemma Ek_eq (p : PMF (Cube N)) (k : ℕ) : weightEnergy p k = Ek p k := by
  unfold weightEnergy Ek
  rw [Finset.powersetCard_eq_filter, Finset.powerset_univ, Finset.sum_filter]
  simp [PauliMixedness.Randomized.Aux.fourierCoeff_eq_sum, aa]

lemma energy_eq (p : PMF (Cube N)) : ∑ U, aa p U ^ 2 = 1 + fourierEnergy p := by
  unfold fourierEnergy
  have : ∀ U : Finset (Fin N), aa p U ^ 2 =
      (if U = ∅ then aa p U ^ 2 else 0) + (if U = ∅ then 0 else fourierCoeff p U ^ 2) := by
    intro U; by_cases h : U = ∅ <;>
      simp [h, PauliMixedness.Randomized.Aux.fourierCoeff_eq_sum, aa]
  rw [Finset.sum_congr rfl (fun U _ => this U), Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp [aa_empty]

lemma batch_bound (N k : ℕ) (hkN : k ≤ N) (Δ β : ℝ) (hΔ : 0 < Δ) (hβ : 0 < β) :
    320000 * (N.choose k : ℝ) ≤ (krawtBatchSize N k Δ β : ℝ) ^ 2 * (β * Δ) ^ 2 ∧
      0 < krawtBatchSize N k Δ β := by
  have hC : (1 : ℝ) ≤ N.choose k := by exact_mod_cast Nat.choose_pos hkN
  have hbd : 0 < β * Δ := mul_pos hβ hΔ
  have hle : 400 * Real.sqrt (2 * (N.choose k : ℝ)) / (β * Δ) ≤ krawtBatchSize N k Δ β :=
    Nat.le_ceil _
  have hs : Real.sqrt (2 * (N.choose k : ℝ)) ^ 2 = 2 * N.choose k := Real.sq_sqrt (by positivity)
  have hs0 : 0 < Real.sqrt (2 * (N.choose k : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  have h1 : 400 * Real.sqrt (2 * (N.choose k : ℝ)) ≤ krawtBatchSize N k Δ β * (β * Δ) := by
    rwa [div_le_iff₀ hbd] at hle
  have h2 : (400 * Real.sqrt (2 * (N.choose k : ℝ))) ^ 2 ≤
      (krawtBatchSize N k Δ β * (β * Δ)) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
  have h3 : (400 * Real.sqrt (2 * (N.choose k : ℝ))) ^ 2 = 320000 * N.choose k := by
    rw [mul_pow, hs]; ring
  constructor
  · rw [h3, mul_pow] at h2; exact h2
  · have h4 : 0 < 400 * Real.sqrt (2 * (N.choose k : ℝ)) / (β * Δ) := by positivity
    have : (0 : ℝ) < krawtBatchSize N k Δ β := lt_of_lt_of_le h4 hle
    exact_mod_cast this

open Classical in
lemma uniform_case (N k : ℕ) (hk1 : 1 ≤ k) (hkN : k ≤ N) (Δ β : ℝ) (hΔ : 0 < Δ) (hβ : 0 < β) :
    ∑ X : Fin (krawtBatchSize N k Δ β) → Cube N, ∑ Y : Fin (krawtBatchSize N k Δ β) → Cube N,
        (∏ a, mass (cubeUniform N) (X a)) * (∏ b, mass (cubeUniform N) (Y b)) *
          (if krawtBaseYes k Δ β X Y then (1 : ℝ) else 0) ≤ 1 / 4 := by
  obtain ⟨hm2, hm⟩ := batch_bound N k hkN Δ β hΔ hβ
  set m := krawtBatchSize N k Δ β with hmdef
  set p := cubeUniform N with hpdef
  have hEk : Ek p k = 0 := by
    unfold Ek; apply Finset.sum_eq_zero; intro S hS
    have : S ≠ ∅ := by
      intro h; rw [Finset.mem_powersetCard, h] at hS; simp at hS; omega
    rw [aa_uniform S this]; ring
  have hU : ∑ U, aa p U ^ 2 = 1 := by
    rw [Finset.sum_eq_single ∅ (fun U _ hU => by rw [aa_uniform U hU]; ring) (by simp)]
    rw [aa_empty]; ring
  have hV := var_bound m k hm p 1 one_pos
  rw [hEk, hU] at hV
  set t := β * Δ / 50 with htdef
  have ht : 0 < t := by positivity
  have hind : ∀ X Y : Fin m → Cube N, (if krawtBaseYes k Δ β X Y then (1 : ℝ) else 0) ≤
      (1 / t ^ 2) * (W m k X Y - Ek p k) ^ 2 := by
    intro X Y
    split_ifs with h
    · unfold krawtBaseYes at h; rw [stat_eq] at h
      rw [hEk, sub_zero, one_div, inv_mul_eq_div, le_div_iff₀ (by positivity), one_mul]
      exact pow_le_pow_left₀ ht.le h 2
    · positivity
  have h1 := E2_mono m p _ _ hind
  rw [E2_smul] at h1
  change E2 m p (fun X Y => if krawtBaseYes k Δ β X Y then (1 : ℝ) else 0) ≤ 1 / 4
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have h2 : (1 / t ^ 2) * ((1 : ℝ) * 0 ^ 2 + (1 + 1 / 1) / (m : ℝ) ^ 2 * ((N.choose k : ℝ) * 1))
      ≤ 1 / 4 := by
    rw [htdef]
    have hbd : 0 < β * Δ := mul_pos hβ hΔ
    rw [show (1 / (β * Δ / 50) ^ 2) * ((1 : ℝ) * 0 ^ 2 + (1 + 1 / 1) / (m : ℝ) ^ 2 *
      ((N.choose k : ℝ) * 1)) = 5000 * (N.choose k : ℝ) / ((m : ℝ) ^ 2 * (β * Δ) ^ 2) by
      field_simp; ring]
    rw [div_le_iff₀ (by positivity)]
    linarith
  have h3 := mul_le_mul_of_nonneg_left hV (show (0 : ℝ) ≤ 1 / t ^ 2 by positivity)
  rw [hEk] at h1
  linarith

open Classical in
lemma wc_case (N k : ℕ) (hkN : k ≤ N) (Δ β : ℝ) (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1) (hβ : 0 < β)
    (p : PMF (Cube N)) (hw : WiseCorrelated p Δ k β) :
    3 / 4 ≤ ∑ X : Fin (krawtBatchSize N k Δ β) → Cube N, ∑ Y : Fin (krawtBatchSize N k Δ β) → Cube N,
        (∏ a, mass p (X a)) * (∏ b, mass p (Y b)) *
          (if krawtBaseYes k Δ β X Y then (1 : ℝ) else 0) := by
  obtain ⟨hm2, hm⟩ := batch_bound N k hkN Δ β hΔ hβ
  set m := krawtBatchSize N k Δ β with hmdef
  obtain ⟨hw1, hw2⟩ := hw
  rw [Ek_eq] at hw1 hw2
  set e := Ek p k with hedef
  set F := fourierEnergy p with hFdef
  have hU := energy_eq p
  have hV := var_bound m k hm p (1 / 100) (by norm_num)
  rw [hU] at hV
  have hbd : 0 < β * Δ := mul_pos hβ hΔ
  have he : 0 < e := lt_of_lt_of_le hbd hw2
  have h1F : 0 ≤ 1 + F := by rw [← hU]; exact Finset.sum_nonneg (fun U _ => sq_nonneg _)
  set s := 49 / 50 * e with hsdef
  have hs : 0 < s := by positivity
  have hind : ∀ X Y : Fin m → Cube N, 1 + (-1) * (if krawtBaseYes k Δ β X Y then (1 : ℝ) else 0) ≤
      (1 / s ^ 2) * (W m k X Y - e) ^ 2 := by
    intro X Y
    split_ifs with h
    · have : 0 ≤ (1 / s ^ 2) * (W m k X Y - e) ^ 2 := by positivity
      linarith
    · unfold krawtBaseYes at h; rw [stat_eq] at h; push Not at h
      have hk : s ≤ e - W m k X Y := by rw [hsdef]; linarith
      have hk2 : s ^ 2 ≤ (W m k X Y - e) ^ 2 := by
        rw [show (W m k X Y - e) ^ 2 = (e - W m k X Y) ^ 2 by ring]
        exact pow_le_pow_left₀ hs.le hk 2
      rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
      linarith
  have h1 := E2_mono m p _ _ hind
  rw [E2_add, E2_smul, E2_one, E2_smul] at h1
  change 3 / 4 ≤ E2 m p (fun X Y => if krawtBaseYes k Δ β X Y then (1 : ℝ) else 0)
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hM : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
  have a2 : (β * Δ) ^ 2 * (1 + F) ≤ 2 * e ^ 2 := by
    have b1 : (β * Δ) ^ 2 ≤ e ^ 2 := pow_le_pow_left₀ hbd.le hw2 2
    have b2 : (β * Δ) ^ 2 * F = (β * Δ * Δ) * (β * F) := by ring
    have b3 : (β * Δ * Δ) * (β * F) ≤ (β * Δ * Δ) * e :=
      mul_le_mul_of_nonneg_left hw1 (by positivity)
    have b4 : (β * Δ * Δ) * e ≤ (β * Δ) * e := by
      apply mul_le_mul_of_nonneg_right _ he.le
      nlinarith
    have b5 : (β * Δ) * e ≤ e * e := mul_le_mul_of_nonneg_right hw2 he.le
    nlinarith
  have hCF : (N.choose k : ℝ) * (1 + F) * 320000 ≤ (m : ℝ) ^ 2 * (2 * e ^ 2) := by
    have a1 := mul_le_mul_of_nonneg_right hm2 h1F
    have a3 : (m : ℝ) ^ 2 * (β * Δ) ^ 2 * (1 + F) ≤ (m : ℝ) ^ 2 * (2 * e ^ 2) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left a2 hM.le
    linarith
  have hT : (1 + 1 / (1 / 100 : ℝ)) / (m : ℝ) ^ 2 * ((N.choose k : ℝ) * (1 + F)) ≤
      101 * (2 * e ^ 2) / 320000 := by
    rw [show (1 + 1 / (1 / 100 : ℝ)) = 101 by norm_num, div_mul_eq_mul_div,
      div_le_div_iff₀ hM (by norm_num)]
    nlinarith
  have hV2 : E2 m p (fun X Y => (W m k X Y - e) ^ 2) ≤ e ^ 2 * (1 / 100 + 202 / 320000) := by
    linarith
  have h3 := mul_le_mul_of_nonneg_left hV2 (show (0 : ℝ) ≤ 1 / s ^ 2 by positivity)
  have h4 : 1 / s ^ 2 * (e ^ 2 * (1 / 100 + 202 / 320000)) ≤ 1 / 4 := by
    rw [hsdef]
    rw [show 1 / (49 / 50 * e) ^ 2 * (e ^ 2 * (1 / 100 + 202 / 320000)) =
      (1 / 100 + 202 / 320000) * 2500 / 2401 by field_simp; ring]
    norm_num
  linarith

end PMAux.KB
end

open Classical in
theorem solution (N k : ℕ) (hk1 : 1 ≤ k) (hkN : k ≤ N) (Δ β : ℝ)
    (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1) (hβ : 0 < β) (hβ1 : β ≤ 1) (p : PMF (Cube N)) :
    (p = cubeUniform N →
      ∑ X : Fin (krawtBatchSize N k Δ β) → Cube N, ∑ Y : Fin (krawtBatchSize N k Δ β) → Cube N,
        (∏ a, mass p (X a)) * (∏ b, mass p (Y b)) *
          (if krawtBaseYes k Δ β X Y then (1 : ℝ) else 0) ≤ 1 / 4) ∧
    (WiseCorrelated p Δ k β →
      3 / 4 ≤ ∑ X : Fin (krawtBatchSize N k Δ β) → Cube N, ∑ Y : Fin (krawtBatchSize N k Δ β) → Cube N,
        (∏ a, mass p (X a)) * (∏ b, mass p (Y b)) *
          (if krawtBaseYes k Δ β X Y then (1 : ℝ) else 0)) := by
  refine ⟨fun h => ?_, fun h => PMAux.KB.wc_case N k hkN Δ β hΔ hΔ1 hβ p h⟩
  subst h
  exact PMAux.KB.uniform_case N k hk1 hkN Δ β hΔ hβ
