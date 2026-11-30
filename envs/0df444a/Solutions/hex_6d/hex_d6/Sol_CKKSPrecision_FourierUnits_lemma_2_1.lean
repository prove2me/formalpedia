-- Prove2me | solution 1 for CKKSPrecision.FourierUnits.lemma_2_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:18:17.97375+00:00
-- url     : https://prove2.me/submissions/b1596df4-d962-47fd-bd9d-2988268e75c8

import Definitions.hex_fb.hex_c9.Def_CKKSPrecision_FourierUnits_arithmetic_model

set_option autoImplicit false

noncomputable section

namespace CKKSAux_l21

open CKKSPrecision.FourierUnits

variable (m : ℕ+)

lemma hz : IsPrimitiveRoot (zeta m) (m : ℕ) := by
  unfold zeta; exact IsCyclotomicExtension.zeta_spec _ ℚ _

lemma zpm (n : ℕ) : zeta m ^ (n % (m : ℕ)) = zeta m ^ n := by
  have h := (hz m).eq_orderOf
  have := pow_mod_orderOf (zeta m) n
  rwa [← h] at this

open Classical in
/-- Total unit-valued wrapper. -/
def U (x : K m) : (K m)ˣ := if h : x = 0 then 1 else Units.mk0 x h

lemma U_val {x : K m} (hx : x ≠ 0) : ((U m x : (K m)ˣ) : K m) = x := by
  unfold U; rw [dif_neg hx]; rfl

lemma zeta_mem : zeta m ∈ R m := Algebra.subset_adjoin rfl

lemma zeta_pow_mem (k : ℕ) : zeta m ^ k ∈ R m := pow_mem (zeta_mem m) k

lemma geom_mem {x : K m} (hx : x ∈ R m) (n : ℕ) : ∑ i ∈ Finset.range n, x ^ i ∈ R m :=
  Subalgebra.sum_mem _ fun i _ => pow_mem hx i

lemma mem_integralUnits_iff (u : (K m)ˣ) :
    u ∈ integralUnits m ↔ (u : K m) ∈ R m ∧ ((u⁻¹ : (K m)ˣ) : K m) ∈ R m := by
  unfold integralUnits
  rw [MonoidHom.mem_range]
  constructor
  · rintro ⟨w, rfl⟩
    refine ⟨(w : R m).2, ?_⟩
    rw [← map_inv]
    exact ((w⁻¹ : (R m)ˣ) : R m).2
  · rintro ⟨h1, h2⟩
    refine ⟨⟨⟨u, h1⟩, ⟨((u⁻¹ : (K m)ˣ) : K m), h2⟩, ?_, ?_⟩, ?_⟩
    · apply Subtype.ext; simp
    · apply Subtype.ext; simp
    · apply Units.ext; rfl

lemma geom_div {x : K m} (hx : x ≠ 1) (n : ℕ) :
    (1 - x ^ n) / (1 - x) = ∑ i ∈ Finset.range n, x ^ i := by
  have h1 : (1 : K m) - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  rw [div_eq_iff h1]
  have := geom_sum_mul x n
  linear_combination this

lemma one_lt : 1 < (m : ℕ) → zeta m ≠ 1 := fun h => (hz m).ne_one h

lemma zeta_pow_ne_one {a : ℕ} (h1 : 1 < (m : ℕ)) (ha : Nat.Coprime a (m : ℕ)) : zeta m ^ a ≠ 1 := by
  intro h
  rw [(hz m).pow_eq_one_iff_dvd] at h
  have := Nat.gcd_eq_right h
  rw [Nat.gcd_comm, Nat.Coprime.gcd_eq_one ha.symm] at this
  omega

lemma c_mem (a : ℕ) (h1 : 1 < (m : ℕ)) : c m a ∈ R m := by
  unfold c
  rw [geom_div m (one_lt m h1)]
  exact geom_mem m (zeta_mem m) a

lemma c_inv_mem {a : ℕ} (h1 : 1 < (m : ℕ)) (ha : Nat.Coprime a (m : ℕ)) : (c m a)⁻¹ ∈ R m := by
  obtain ⟨b, -, hb⟩ := Nat.exists_mul_mod_eq_one_of_coprime ha h1
  have hz1 : zeta m = (zeta m ^ a) ^ b := by
    rw [← pow_mul, ← zpm m (a * b), hb, pow_one]
  unfold c
  rw [inv_div]
  rw [show (1 - zeta m) / (1 - zeta m ^ a) = (1 - (zeta m ^ a) ^ b) / (1 - zeta m ^ a) by
    rw [← hz1]]
  rw [geom_div m (zeta_pow_ne_one m h1 ha)]
  exact geom_mem m (zeta_pow_mem m a) b

lemma one_sub_ne {a : ℕ} (h1 : 1 < (m : ℕ)) (ha : Nat.Coprime a (m : ℕ)) : (1 : K m) - zeta m ^ a ≠ 0 :=
  sub_ne_zero.mpr (Ne.symm (zeta_pow_ne_one m h1 ha))

lemma c_ne {a : ℕ} (h1 : 1 < (m : ℕ)) (ha : Nat.Coprime a (m : ℕ)) : c m a ≠ 0 := by
  unfold c
  exact div_ne_zero (one_sub_ne m h1 ha) (sub_ne_zero.mpr (Ne.symm (one_lt m h1)))

/-- The generating set of the right-hand side. -/
def Gset (S : Finset ℕ) : Set (K m)ˣ := {u : (K m)ˣ |
      (u : K m) = -1 ∨ (u : K m) = zeta m ∨
        ∃ a ∈ S, a ≠ 1 ∧ (u : K m) = c m a}

lemma c_unit_mem (S : Finset ℕ) (hS : IsRepresentatives m S) (h1 : 1 < (m : ℕ)) {b : ℕ} (hb : b ∈ S) :
    U m (c m b) ∈ Subgroup.closure (Gset m S) := by
  by_cases hb1 : b = 1
  · subst hb1
    have : U m (c m 1) = 1 := by
      apply Units.ext
      rw [U_val m (c_ne m h1 (Nat.coprime_one_left _))]
      unfold c; simp only [pow_one]
      exact div_self (sub_ne_zero.mpr (Ne.symm (one_lt m h1)))
    rw [this]; exact Subgroup.one_mem _
  · apply Subgroup.subset_closure
    right; right
    exact ⟨b, hb, hb1, U_val m (c_ne m h1 (hS.2.1 b hb).2.2)⟩

lemma neg_one_mem (S : Finset ℕ) : U m (-1) ∈ Subgroup.closure (Gset m S) :=
  Subgroup.subset_closure (Or.inl (U_val m (by norm_num)))

lemma zeta_unit_mem (S : Finset ℕ) (h1 : 1 < (m : ℕ)) : U m (zeta m) ∈ Subgroup.closure (Gset m S) :=
  Subgroup.subset_closure (Or.inr (Or.inl (U_val m ((hz m).ne_zero (by omega)))))

/-- Coprime case: `1 - ζ^k = (1-ζ) · (element of the closure)`. -/
lemma coprime_case (S : Finset ℕ) (hS : IsRepresentatives m S) (h1 : 1 < (m : ℕ)) {k : ℕ}
    (hk : Nat.Coprime k (m : ℕ)) (u : (K m)ˣ) (hu : (u : K m) = 1 - zeta m ^ k) :
    u ∈ Subgroup.closure (Gset m S) ⊔ Subgroup.zpowers (U m (1 - zeta m)) := by
  set k' := k % (m : ℕ) with hk'
  have hk'cop : Nat.Coprime k' (m : ℕ) := by
    rw [hk']; unfold Nat.Coprime; rw [← Nat.gcd_rec, Nat.gcd_comm]; exact hk
  have hk'lt : k' < (m : ℕ) := Nat.mod_lt _ m.pos
  have hk'pos : 1 ≤ k' := by
    by_contra h0
    have : k' = 0 := by omega
    rw [this, Nat.coprime_zero_left] at hk'cop
    omega
  have hzk : zeta m ^ k = zeta m ^ k' := (zpm m k).symm
  have hπ : (1 : K m) - zeta m ≠ 0 := sub_ne_zero.mpr (Ne.symm (one_lt m h1))
  obtain ⟨b, ⟨hbS, hcase⟩, -⟩ := hS.2.2 k' hk'pos hk'lt hk'cop
  obtain ⟨hb1, hblt, hbcop⟩ := hS.2.1 b hbS
  rw [Subgroup.mem_sup]
  refine ⟨u * (U m (1 - zeta m))⁻¹, ?_, U m (1 - zeta m), Subgroup.mem_zpowers _, by group⟩
  have hval : ((u * (U m (1 - zeta m))⁻¹ : (K m)ˣ) : K m) = c m k' := by
    rw [Units.val_mul, Units.val_inv_eq_inv_val, U_val m hπ, hu, hzk]
    unfold c; rw [div_eq_mul_inv]
  rcases hcase with h | h
  · rw [Nat.mod_eq_of_lt hk'lt, Nat.mod_eq_of_lt hblt] at h
    have : u * (U m (1 - zeta m))⁻¹ = U m (c m b) := by
      apply Units.ext; rw [hval, U_val m (c_ne m h1 hbcop), h]
    rw [this]; exact c_unit_mem m S hS h1 hbS
  · rw [Nat.mod_eq_of_lt hk'lt, Nat.mod_eq_of_lt (by omega : (m : ℕ) - b < (m : ℕ))] at h
    have hz0 : zeta m ≠ 0 := (hz m).ne_zero (by omega)
    have : u * (U m (1 - zeta m))⁻¹ = U m (-1) * U m (zeta m) ^ ((m : ℕ) - b) * U m (c m b) := by
      apply Units.ext
      rw [hval, Units.val_mul, Units.val_mul, Units.val_pow_eq_pow_val, U_val m (by norm_num),
        U_val m hz0, U_val m (c_ne m h1 hbcop), h]
      unfold c
      have hm1 : zeta m ^ ((m : ℕ) - b) * zeta m ^ b = 1 := by
        rw [← pow_add, Nat.sub_add_cancel hblt.le]; exact (hz m).pow_eq_one
      field_simp
      linear_combination -hm1
    rw [this]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (neg_one_mem m S)
      (Subgroup.pow_mem _ (zeta_unit_mem m S h1) _)) (c_unit_mem m S hS h1 hbS)

lemma distrib (p n e b : ℕ) (hp : p.Prime) (hmeq : (m : ℕ) = p ^ n) (he : e < n) :
    (1 : K m) - zeta m ^ (p ^ e * b) =
      ∏ c ∈ Finset.range (p ^ e), (1 - zeta m ^ (b + c * p ^ (n - e))) := by
  have hN : 0 < p ^ e := pow_pos hp.pos e
  haveI : NeZero (p ^ e) := ⟨hN.ne'⟩
  have hdiv : (m : ℕ) / p ^ (n - e) = p ^ e := by
    rw [hmeq, Nat.pow_div (by omega) hp.pos]; congr 1; omega
  have hω : IsPrimitiveRoot (zeta m ^ (p ^ (n - e))) (p ^ e) := by
    have := (hz m).pow_of_dvd (p := p ^ (n - e)) (pow_ne_zero _ hp.ne_zero) (by rw [hmeq]; exact Nat.pow_dvd_pow p (by omega))
    rwa [hdiv] at this
  have key := hω.pow_sub_pow_eq_prod_sub_mul (x := (1 : K m)) (y := zeta m ^ b) hN
  rw [one_pow, ← pow_mul, mul_comm b] at key
  rw [key]
  symm
  apply Finset.prod_nbij (fun c => (zeta m ^ (p ^ (n - e))) ^ c)
  · intro c _
    rw [Polynomial.mem_nthRootsFinset hN, ← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow]
  · intro i hi j hj hij
    exact hω.pow_inj (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) hij
  · intro μ hμ
    rw [Finset.mem_coe, Polynomial.mem_nthRootsFinset hN] at hμ
    obtain ⟨i, hi, hie⟩ := hω.eq_pow_of_pow_eq_one hμ
    exact ⟨i, Finset.mem_range.mpr hi, hie⟩
  · intro c _
    rw [← pow_mul, ← pow_add]
    congr 2
    ring

lemma general_case (S : Finset ℕ) (hS : IsRepresentatives m S) (h1 : 1 < (m : ℕ))
    (p n : ℕ) (hp : p.Prime) (hmeq : (m : ℕ) = p ^ n) {a : ℕ} (ha1 : 1 ≤ a) (ha2 : a < (m : ℕ))
    (u : (K m)ˣ) (hu : (u : K m) = 1 - zeta m ^ a) :
    u ∈ Subgroup.closure (Gset m S) ⊔ Subgroup.zpowers (U m (1 - zeta m)) := by
  obtain ⟨e, b, hpb, hab⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : a ≠ 0) p hp.ne_one
  have hb0 : b ≠ 0 := by rintro rfl; simp at hab; omega
  have he : e < n := by
    have h3 : p ^ e < p ^ n := by
      calc p ^ e ≤ p ^ e * b := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hb0)
        _ = a := hab.symm
        _ < p ^ n := hmeq ▸ ha2
    exact (Nat.pow_lt_pow_iff_right hp.one_lt).mp h3
  have hcop : ∀ c : ℕ, Nat.Coprime (b + c * p ^ (n - e)) (m : ℕ) := by
    intro c
    rw [hmeq]
    apply Nat.Coprime.pow_right
    apply Nat.coprime_comm.mp
    apply (Nat.Prime.coprime_iff_not_dvd hp).mpr
    intro hd
    have h2 : p ∣ c * p ^ (n - e) := dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) c
    exact hpb ((Nat.dvd_add_left h2).mp hd)
  have hprod : u = ∏ c ∈ Finset.range (p ^ e), U m (1 - zeta m ^ (b + c * p ^ (n - e))) := by
    apply Units.ext
    rw [Units.coe_prod, hu, hab, distrib m p n e b hp hmeq he]
    apply Finset.prod_congr rfl
    intro c _
    rw [U_val m (one_sub_ne m h1 (hcop c))]
  rw [hprod]
  exact Subgroup.prod_mem _ fun c _ =>
    coprime_case m S hS h1 (hcop c) _ (U_val m (one_sub_ne m h1 (hcop c)))

lemma not_unit (p n : ℕ) (hp : p.Prime) (hmeq : (m : ℕ) = p ^ (n + 1)) :
    ¬ ∃ w ∈ R m, (1 - zeta m) * w = 1 := by
  rintro ⟨w, hwR, hw⟩
  have := Fact.mk hp
  have : IsCyclotomicExtension {p ^ (n + 1)} ℚ (K m) := by rw [← hmeq]; infer_instance
  have : NeZero (p ^ (n + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hζ' : IsPrimitiveRoot (zeta m) (p ^ (n + 1)) := hmeq ▸ hz m
  have hprime := hζ'.zeta_sub_one_prime
  have hRint : R m ≤ integralClosure ℤ (K m) := by
    unfold R
    rw [Algebra.adjoin_le_iff, Set.singleton_subset_iff]
    exact (hz m).isIntegral m.pos
  have hwint : IsIntegral ℤ w := hRint hwR
  apply hprime.not_isUnit
  refine IsUnit.of_mul_eq_one (-(IsIntegralClosure.mk' (NumberField.RingOfIntegers (K m)) w hwint)) ?_
  apply NumberField.RingOfIntegers.ext
  have e1 : (algebraMap (NumberField.RingOfIntegers (K m)) (K m))
      (-(IsIntegralClosure.mk' (NumberField.RingOfIntegers (K m)) w hwint)) = -w := by
    rw [map_neg, IsIntegralClosure.algebraMap_mk']
  have e2 : (algebraMap (NumberField.RingOfIntegers (K m)) (K m)) hζ'.toInteger = zeta m := rfl
  change (algebraMap (NumberField.RingOfIntegers (K m)) (K m)) _ =
    (algebraMap (NumberField.RingOfIntegers (K m)) (K m)) 1
  rw [map_mul, map_sub, map_one, e1, e2]
  linear_combination hw

end CKKSAux_l21

open CKKSPrecision.FourierUnits CKKSAux_l21 in
theorem solution (m : ℕ+) (hm : 2 < (m : ℕ)) (hp : IsPrimePow (m : ℕ))
    (S : Finset ℕ) (hS : IsRepresentatives m S) :
    cyclotomicUnits m = Subgroup.closure {u : (K m)ˣ |
      (u : K m) = -1 ∨ (u : K m) = zeta m ∨
        ∃ a ∈ S, a ≠ 1 ∧ (u : K m) = c m a} := by
  show cyclotomicUnits m = Subgroup.closure (Gset m S)
  obtain ⟨p, n, hpp, hn, hmeq⟩ := hp
  have hp : p.Prime := Nat.prime_iff.mpr hpp
  have h1 : 1 < (m : ℕ) := by omega
  have hz0 : zeta m ≠ 0 := (hz m).ne_zero (by omega)
  have hπ : (1 : K m) - zeta m ≠ 0 := sub_ne_zero.mpr (Ne.symm (one_lt m h1))
  have hGI : Gset m S ⊆ integralUnits m := by
    intro u hu
    rw [SetLike.mem_coe, mem_integralUnits_iff, Units.val_inv_eq_inv_val]
    rcases hu with h | h | ⟨a, haS, -, h⟩
    · rw [h, inv_neg, inv_one]
      exact ⟨neg_mem (one_mem _), neg_mem (one_mem _)⟩
    · refine ⟨h ▸ zeta_mem m, ?_⟩
      rw [h]
      have : (zeta m)⁻¹ = zeta m ^ ((m : ℕ) - 1) := by
        apply inv_eq_of_mul_eq_one_left
        rw [← pow_succ, Nat.sub_add_cancel h1.le]; exact (hz m).pow_eq_one
      rw [this]; exact zeta_pow_mem m _
    · rw [h]; exact ⟨c_mem m a h1, c_inv_mem m h1 (hS.2.1 a haS).2.2⟩
  have hGC : Gset m S ⊆ Subgroup.closure (circularGenerators m) := by
    intro u hu
    rcases hu with h | h | ⟨a, haS, -, h⟩
    · exact Subgroup.subset_closure (Or.inl h)
    · exact Subgroup.subset_closure (Or.inr (Or.inl h))
    · obtain ⟨ha1, ha2, hacop⟩ := hS.2.1 a haS
      have : u = U m (1 - zeta m ^ a) * (U m (1 - zeta m))⁻¹ := by
        apply Units.ext
        rw [Units.val_mul, Units.val_inv_eq_inv_val, U_val m (one_sub_ne m h1 hacop), U_val m hπ, h]
        unfold c; rw [div_eq_mul_inv]
      rw [this]
      refine Subgroup.mul_mem _ (Subgroup.subset_closure ?_) (Subgroup.inv_mem _ (Subgroup.subset_closure ?_))
      · exact Or.inr (Or.inr ⟨a, ha1, ha2, U_val m (one_sub_ne m h1 hacop)⟩)
      · exact Or.inr (Or.inr ⟨1, le_rfl, h1, by rw [pow_one]; exact U_val m hπ⟩)
  have hTI : Subgroup.closure (Gset m S) ≤ integralUnits m := (Subgroup.closure_le _).mpr hGI
  apply le_antisymm
  · intro u hu
    unfold cyclotomicUnits at hu
    obtain ⟨hu1, hu2⟩ := Subgroup.mem_inf.mp hu
    have hmain : Subgroup.closure (circularGenerators m) ≤
        Subgroup.closure (Gset m S) ⊔ Subgroup.zpowers (U m (1 - zeta m)) := by
      rw [Subgroup.closure_le]
      intro g hg
      rcases hg with h | h | ⟨a, ha1, ha2, h⟩
      · exact Subgroup.mem_sup_left (Subgroup.subset_closure (Or.inl h))
      · exact Subgroup.mem_sup_left (Subgroup.subset_closure (Or.inr (Or.inl h)))
      · exact general_case m S hS h1 p n hp hmeq.symm ha1 ha2 g h
    obtain ⟨y, hy, z, hz', hyz⟩ := Subgroup.mem_sup.mp (hmain hu2)
    obtain ⟨N, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz'
    have hzI : U m (1 - zeta m) ^ N ∈ integralUnits m := by
      have : U m (1 - zeta m) ^ N = y⁻¹ * u := by rw [← hyz]; group
      rw [this]; exact Subgroup.mul_mem _ (Subgroup.inv_mem _ (hTI hy)) hu1
    have hN : N = 0 := by
      by_contra hN0
      set π := U m (1 - zeta m) with hπdef
      have hk : π ^ N.natAbs ∈ integralUnits m := by
        rcases Int.natAbs_eq N with h | h
        · rw [h, zpow_natCast] at hzI; exact hzI
        · rw [h, zpow_neg, zpow_natCast] at hzI; simpa using Subgroup.inv_mem _ hzI
      have hk1 : N.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hN0
      have hinv := ((mem_integralUnits_iff m _).mp hk).2
      obtain ⟨k', hk'⟩ : ∃ k', n = k' + 1 := ⟨n - 1, by omega⟩
      apply not_unit m p k' hp (by rw [← hmeq, hk'])
      refine ⟨((π ^ (N.natAbs - 1) : (K m)ˣ) : K m) * (((π ^ N.natAbs)⁻¹ : (K m)ˣ) : K m), ?_, ?_⟩
      · refine Subalgebra.mul_mem _ ?_ hinv
        rw [Units.val_pow_eq_pow_val, hπdef, U_val m hπ]
        exact pow_mem (Subalgebra.sub_mem _ (Subalgebra.one_mem _) (zeta_mem m)) _
      · have : (1 : K m) - zeta m = (π : K m) := by rw [hπdef, U_val m hπ]
        rw [this, ← mul_assoc, ← Units.val_mul, ← Units.val_mul, mul_pow_sub_one hk1, mul_inv_cancel,
          Units.val_one]
    rw [← hyz, hN, zpow_zero, mul_one]
    exact hy
  · exact le_inf hTI ((Subgroup.closure_le _).mpr hGC)
