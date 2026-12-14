-- Prove2me | solution 1 for SunGroupIso.Class2.lemma_4_8
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T10:27:22.844623+00:00
-- url     : https://prove2.me/submissions/1e0a02d7-af55-4b1e-b6a6-768280fba02e

import Mathlib
import Definitions.hex_56.hex_a3.Def_SunGroupIso_Class2_Basic

set_option autoImplicit false

open scoped Classical commutatorElement

open SunGroupIso.Class2
open ExponomialAssortment.FPTAS (encodeNat)
open GroupIsoPoly (encPair cayley)

namespace P2M_5baf0c66

variable {G : Type*} [CommGroup G]

/-- `y` is a basis of the finite abelian group `G`. -/
def IsBas {ι : Type*} [Fintype ι] (y : ι → G) : Prop :=
  (∀ a : G, ∃ c : ι → ℤ, ∏ i, y i ^ c i = a) ∧
  (∀ c : ι → ℤ, ∏ i, y i ^ c i = 1 → ∀ i, y i ^ c i = 1)

lemma exists_bas [Finite G] : ∃ (ι : Type) (_ : Fintype ι) (y : ι → G), IsBas y := by
  classical
  obtain ⟨ι, hι, n, hn, ⟨e⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite G
  have hnz : ∀ i, NeZero (n i) := fun i => ⟨by have := hn i; omega⟩
  refine ⟨ι, hι, fun i => e.symm (Pi.mulSingle i (Multiplicative.ofAdd 1)), ?_⟩
  have key : ∀ c : ι → ℤ, ∏ i, (e.symm (Pi.mulSingle i (Multiplicative.ofAdd 1))) ^ c i =
      e.symm (fun i => Multiplicative.ofAdd ((c i : ℤ) : ZMod (n i))) := by
    intro c
    simp only [← map_zpow, ← map_prod]
    congr 1
    rw [← Finset.univ_prod_mulSingle (fun i => Multiplicative.ofAdd ((c i : ℤ) : ZMod (n i)))]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Pi.mulSingle_zpow, ← ofAdd_zsmul, zsmul_one]
  constructor
  · intro a
    refine ⟨fun i => ((Multiplicative.toAdd (e a i)).val : ℤ), ?_⟩
    rw [key]
    apply e.injective
    rw [MulEquiv.apply_symm_apply]
    funext i
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    rfl
  · intro c hc i
    rw [key] at hc
    have hc' : (fun i => Multiplicative.ofAdd ((c i : ℤ) : ZMod (n i))) = 1 := by
      have := congrArg e hc
      simpa using this
    have hci := congrFun hc' i
    simp only [Pi.one_apply] at hci
    rw [← map_zpow, ← Pi.mulSingle_zpow, ← ofAdd_zsmul, zsmul_one, hci, Pi.mulSingle_one, map_one]

lemma prod_update {ι : Type*} [Fintype ι] [DecidableEq ι] (y : ι → G) (i0 : ι) (u : G)
    (c : ι → ℤ) :
    ∏ i, Function.update y i0 u i ^ c i = u ^ c i0 * ∏ i, y i ^ Function.update c i0 0 i := by
  rw [Fintype.prod_eq_mul_prod_compl i0,
    Fintype.prod_eq_mul_prod_compl i0 (fun i => y i ^ Function.update c i0 0 i)]
  simp only [Function.update_self, zpow_zero, one_mul]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  have : i ≠ i0 := by simpa using hi
  simp [Function.update_of_ne this]

lemma bas_update {ι : Type*} [Fintype ι] [DecidableEq ι] {y : ι → G} (hy : IsBas y) (i0 : ι)
    (d : ι → ℤ) (hcop : IsCoprime (d i0) (orderOf (y i0) : ℤ))
    (hord : ∀ i, y i ^ (d i * orderOf (y i0)) = 1) :
    IsBas (Function.update y i0 (∏ i, y i ^ d i)) := by
  set u := ∏ i, y i ^ d i with hu
  set n0 : ℤ := ((orderOf (y i0) : ℕ) : ℤ) with hn0
  have hyn0 : y i0 ^ n0 = 1 := by rw [hn0, zpow_natCast, pow_orderOf_eq_one]
  have key : ∀ c : ι → ℤ, ∏ i, Function.update y i0 u i ^ c i =
      ∏ i, y i ^ (d i * c i0 + Function.update c i0 0 i) := by
    intro c
    rw [prod_update, hu, ← Finset.prod_zpow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← zpow_mul, ← zpow_add]
  obtain ⟨s, t, hst⟩ := hcop
  constructor
  · intro a
    obtain ⟨e, he⟩ := hy.1 a
    refine ⟨Function.update (fun i => e i - s * e i0 * d i) i0 (s * e i0), ?_⟩
    rw [key, ← he]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : i = i0
    · subst hi
      simp only [Function.update_self, add_zero]
      have : d i * (s * e i) = e i + n0 * (-(t * e i)) := by linear_combination (e i) * hst
      rw [this, zpow_add, zpow_mul, hyn0, one_zpow, mul_one]
    · simp only [Function.update_of_ne hi, Function.update_self]
      congr 1
      ring
  · intro c hc i
    rw [key] at hc
    have h1 := hy.2 _ hc
    have hi0 := h1 i0
    simp only [Function.update_self, add_zero] at hi0
    have hdvd : n0 ∣ d i0 * c i0 := orderOf_dvd_iff_zpow_eq_one.mpr hi0
    have hcop' : IsCoprime n0 (d i0) := (show IsCoprime (d i0) n0 from ⟨s, t, hst⟩).symm
    obtain ⟨q, hq⟩ := hcop'.dvd_of_dvd_mul_left hdvd
    have hpow : ∀ j, y j ^ (d j * c i0) = 1 := by
      intro j
      rw [hq, ← mul_assoc, zpow_mul, hord j, one_zpow]
    by_cases hi : i = i0
    · subst hi
      simp only [Function.update_self]
      rw [hu, ← Finset.prod_zpow]
      exact Finset.prod_eq_one fun j _ => by rw [← zpow_mul]; exact hpow j
    · simp only [Function.update_of_ne hi]
      have := h1 i
      rw [Function.update_of_ne hi, zpow_add, hpow i, one_mul] at this
      exact this

lemma absorb {p : ℕ} (hp : p.Prime) (hpow : ∀ a : G, ∃ j, orderOf a = p ^ j)
    {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∀ (t : ℕ) (y : ι → G) (C : Finset ι) (c : ι → ℤ), IsBas y →
      (∃ T : Finset ℕ, T.card ≤ t ∧ ∀ i, i ∉ C → y i ^ c i ≠ 1 → orderOf (y i) ∈ T) →
      ∃ (y' : ι → G) (C' : Finset ι), IsBas y' ∧ C ⊆ C' ∧ C'.card ≤ C.card + t ∧
        (∀ i ∈ C, y' i = y i) ∧ ∏ i, y i ^ c i ∈ Subgroup.closure (y' '' ↑C') := by
  have base : ∀ (y : ι → G) (C : Finset ι) (c : ι → ℤ), (∀ i, i ∉ C → y i ^ c i = 1) →
      ∏ i, y i ^ c i ∈ Subgroup.closure (y '' ↑C) := by
    intro y C c h
    refine Subgroup.prod_mem _ fun i _ => ?_
    by_cases hi : i ∈ C
    · exact Subgroup.zpow_mem _ (Subgroup.subset_closure
        (Set.mem_image_of_mem y (Finset.mem_coe.mpr hi))) _
    · rw [h i hi]; exact Subgroup.one_mem _
  intro t
  induction t with
  | zero =>
    rintro y C c hy ⟨T, hT, hTmem⟩
    have hT0 : T = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hT)
    refine ⟨y, C, hy, subset_rfl, by simp, fun _ _ => rfl, base y C c fun i hi => ?_⟩
    by_contra h
    have := hTmem i hi h
    rw [hT0] at this
    exact Finset.notMem_empty _ this
  | succ t ih =>
    rintro y C c hy ⟨T, hT, hTmem⟩
    by_cases hall : ∀ i, i ∉ C → y i ^ c i = 1
    · exact ⟨y, C, hy, subset_rfl, by omega, fun _ _ => rfl, base y C c hall⟩
    push Not at hall
    obtain ⟨i1, hi1C, hi1⟩ := hall
    set q := orderOf (y i1) with hq
    have hqT : q ∈ T := hTmem i1 hi1C hi1
    set U := Finset.univ.filter (fun i => i ∉ C ∧ orderOf (y i) = q) with hU
    have hi1U : i1 ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi1C, rfl⟩
    obtain ⟨g', hg', hg'1⟩ := Finset.extract_gcd c ⟨i1, hi1U⟩
    set δ := U.gcd c with hδ
    have hex : ∃ i0 ∈ U, ¬ (p : ℤ) ∣ g' i0 := by
      by_contra hcon
      push Not at hcon
      have h1 : (p : ℤ) ∣ U.gcd g' := Finset.dvd_gcd hcon
      rw [hg'1] at h1
      have h2 := Int.eq_one_of_dvd_one (by positivity) h1
      norm_cast at h2
      exact hp.one_lt.ne' h2
    obtain ⟨i0, hi0U, hi0p⟩ := hex
    have hi0C : i0 ∉ C := (Finset.mem_filter.mp hi0U).2.1
    have hi0q : orderOf (y i0) = q := (Finset.mem_filter.mp hi0U).2.2
    set d : ι → ℤ := fun i => if i ∈ U then g' i else 0 with hd
    set u := ∏ i, y i ^ d i with hu
    have hcop : IsCoprime (d i0) (orderOf (y i0) : ℤ) := by
      obtain ⟨j, hj⟩ := hpow (y i0)
      rw [hj]
      simp only [hd, if_pos hi0U]
      push_cast
      apply IsCoprime.pow_right
      exact ((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr hi0p).symm
    have hord : ∀ i, y i ^ (d i * orderOf (y i0)) = 1 := by
      intro i
      simp only [hd]
      split_ifs with hiU
      · rw [hi0q, mul_comm, zpow_mul, ← (Finset.mem_filter.mp hiU).2.2, zpow_natCast,
          pow_orderOf_eq_one, one_zpow]
      · simp
    have hy' := bas_update hy i0 d hcop hord
    set y' := Function.update y i0 u with hy'def
    set c' : ι → ℤ := fun i => if i ∈ U then 0 else c i with hc'
    have hT' : ∃ T' : Finset ℕ, T'.card ≤ t ∧
        ∀ i, i ∉ insert i0 C → y' i ^ c' i ≠ 1 → orderOf (y' i) ∈ T' := by
      refine ⟨T.erase q, by rw [Finset.card_erase_of_mem hqT]; omega, fun i hi hne => ?_⟩
      have hi0 : i ≠ i0 := fun h => hi (h ▸ Finset.mem_insert_self _ _)
      have hiC : i ∉ C := fun h => hi (Finset.mem_insert_of_mem h)
      have hiU : i ∉ U := by
        intro hiU
        apply hne
        simp [hc', hiU]
      simp only [hy'def, Function.update_of_ne hi0, hc', if_neg hiU] at hne ⊢
      refine Finset.mem_erase.mpr ⟨?_, hTmem i hiC hne⟩
      intro hq'
      exact hiU (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiC, hq'⟩)
    obtain ⟨y'', C'', hy'', hsub, hcard, hagree, hmem⟩ := ih y' (insert i0 C) c' hy' hT'
    refine ⟨y'', C'', hy'', fun i hi => hsub (Finset.mem_insert_of_mem hi), ?_, ?_, ?_⟩
    · have := Finset.card_insert_of_notMem hi0C
      omega
    · intro i hi
      rw [hagree i (Finset.mem_insert_of_mem hi)]
      have : i ≠ i0 := fun h => hi0C (h ▸ hi)
      simp [hy'def, Function.update_of_ne this]
    · have hsplit : ∏ i, y i ^ c i = u ^ δ * ∏ i, y' i ^ c' i := by
        have h1 : ∏ i, y' i ^ c' i = ∏ i, y i ^ c' i := by
          refine Finset.prod_congr rfl fun i _ => ?_
          by_cases hi : i = i0
          · subst hi; simp [hc', hi0U]
          · simp [hy'def, Function.update_of_ne hi]
        rw [h1, hu, ← Finset.prod_zpow, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        by_cases hiU : i ∈ U
        · simp only [hd, hc', if_pos hiU, zpow_zero, mul_one]
          rw [← zpow_mul, hg' i hiU, mul_comm]
        · simp only [hd, hc', if_neg hiU, zpow_zero, one_zpow, one_mul]
      have hu' : u = y'' i0 := by
        rw [hagree i0 (Finset.mem_insert_self _ _)]
        simp [hy'def]
      rw [hsplit, hu']
      exact Subgroup.mul_mem _ (Subgroup.zpow_mem _ (Subgroup.subset_closure
        (Set.mem_image_of_mem y'' (Finset.mem_coe.mpr (hsub (Finset.mem_insert_self _ _))))) _) hmem

lemma mem_closure_compl {ι : Type*} [Fintype ι] [DecidableEq ι] (y : ι → G) (C : Finset ι)
    (g : G) (hg : g ∈ Subgroup.closure (y '' {i | i ∉ C})) :
    ∃ f : ι → ℤ, (∀ i ∈ C, f i = 0) ∧ g = ∏ i, y i ^ f i := by
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    refine ⟨Pi.single i 1, fun j hj => ?_, ?_⟩
    · have : j ≠ i := fun h => hi (h ▸ hj)
      simp [Pi.single_eq_of_ne this]
    · rw [Finset.prod_eq_single i]
      · simp
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · intro h; exact absurd (Finset.mem_univ i) h
  | one => exact ⟨0, fun _ _ => rfl, by simp⟩
  | mul x x' _ _ ihx ihx' =>
    obtain ⟨f, hf, rfl⟩ := ihx
    obtain ⟨f', hf', rfl⟩ := ihx'
    refine ⟨f + f', fun i hi => by simp [hf i hi, hf' i hi], ?_⟩
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Pi.add_apply, zpow_add]
  | inv x _ ihx =>
    obtain ⟨f, hf, rfl⟩ := ihx
    refine ⟨-f, fun i hi => by simp [hf i hi], ?_⟩
    rw [← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Pi.neg_apply, zpow_neg]

lemma decomp_of_bas [Finite G] {ι : Type*} [Fintype ι] [DecidableEq ι] {y : ι → G}
    (hy : IsBas y) (C : Finset ι) :
    DecompWith ⊤ (fun j : Fin C.card => y (C.equivFin.symm j))
      (Subgroup.closure (y '' {i | i ∉ C})) := by
  set e := C.equivFin with he
  set x : Fin C.card → G := fun j => y (e.symm j) with hx
  have reidx : ∀ F : ι → G, ∏ j : Fin C.card, F (e.symm j) = ∏ i ∈ C, F i := by
    intro F
    rw [← Finset.prod_coe_sort C F]
    exact Fintype.prod_equiv e.symm _ _ (fun j => rfl)
  have hpp : ∀ m : Fin C.card → ℕ, prodPow x m = ∏ j, x j ^ m j := fun m => List.prod_ofFn
  refine ⟨fun _ => Subgroup.mem_top _, le_top, fun a _ => ?_⟩
  obtain ⟨ea, hea⟩ := hy.1 a
  set n : ι → ℕ := fun i => (ea i % (orderOf (y i) : ℤ)).toNat with hn
  have hordpos : ∀ i, 0 < orderOf (y i) := fun i => orderOf_pos (y i)
  have hn1 : ∀ i, ((n i : ℕ) : ℤ) = ea i % (orderOf (y i) : ℤ) := fun i =>
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by have := hordpos i; omega))
  have hn2 : ∀ i, y i ^ n i = y i ^ ea i := fun i => by
    rw [← zpow_natCast, hn1, zpow_mod_orderOf]
  have hn3 : ∀ i, n i < orderOf (y i) := fun i => by
    have h1 := hn1 i
    have h2 := Int.emod_lt_of_pos (ea i) (by exact_mod_cast hordpos i : (0:ℤ) < orderOf (y i))
    omega
  have hexist : a = prodPow x (fun j => n (e.symm j)) * ∏ i ∈ Cᶜ, y i ^ n i := by
    rw [hpp, reidx (fun i => y i ^ n i), Finset.prod_mul_prod_compl, ← hea]
    exact Finset.prod_congr rfl fun i _ => (hn2 i).symm
  refine ⟨(fun j => n (e.symm j), ∏ i ∈ Cᶜ, y i ^ n i), ⟨fun j => hn3 _, ?_, hexist⟩, ?_⟩
  · exact Subgroup.prod_mem _ fun i hi =>
      Subgroup.pow_mem _ (Subgroup.subset_closure
        (Set.mem_image_of_mem y (show i ∈ {i | i ∉ C} by simpa using hi))) _
  · rintro ⟨m', k'⟩ ⟨hm', hk', ha'⟩
    simp only at hm' hk' ha'
    obtain ⟨f, hf0, hfk⟩ := mem_closure_compl y C k' hk'
    set M' : ι → ℤ := fun i => if h : i ∈ C then (m' (e ⟨i, h⟩) : ℤ) else 0 with hM'
    have hM'j : ∀ j, M' (e.symm j) = m' j := by
      intro j
      simp [hM', (e.symm j).2]
    have hM'out : ∀ i, i ∉ C → M' i = 0 := by
      intro i hi
      simp [hM', hi]
    have hpx : prodPow x m' = ∏ i, y i ^ M' i := by
      rw [hpp]
      have h1 : ∏ j, x j ^ m' j = ∏ j : Fin C.card, (fun i => y i ^ M' i) (e.symm j) := by
        refine Finset.prod_congr rfl fun j _ => ?_
        simp only [hx]
        rw [hM'j, zpow_natCast]
      rw [h1, reidx (fun i => y i ^ M' i)]
      refine Finset.prod_subset (Finset.subset_univ _) fun i _ hi => ?_
      rw [hM'out i hi, zpow_zero]
    have hE : ∏ i, y i ^ (M' i + f i) = a := by
      rw [ha', hpx, hfk, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [zpow_add]
    have hdiff : ∏ i, y i ^ ((M' i + f i) - ea i) = 1 := by
      have : ∀ i, y i ^ ((M' i + f i) - ea i) = y i ^ (M' i + f i) * (y i ^ ea i)⁻¹ := by
        intro i; rw [zpow_sub]
      simp only [this]
      rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib, hE, hea, mul_inv_cancel]
    have hind := hy.2 _ hdiff
    have hm'eq : m' = fun j => n (e.symm j) := by
      funext j
      have h1 := hind (e.symm j)
      rw [hM'j, hf0 _ (e.symm j).2, add_zero, zpow_sub, mul_inv_eq_one, zpow_natCast,
        ← hn2] at h1
      exact pow_injOn_Iio_orderOf (hm' j) (hn3 _) h1
    refine Prod.ext hm'eq ?_
    simp only
    have := ha'.symm.trans hexist
    rw [hm'eq] at this
    exact mul_left_cancel this

end P2M_5baf0c66

open P2M_5baf0c66 in
theorem solution {p : ℕ} (hp : p.Prime) {G : Type*} [CommGroup G] [Finite G] (hG : IsPGroup p G)
    (b : ℕ) (hb : Monoid.exponent G = p ^ b) (k : ℕ) (g : Fin k → G) :
    ∃ m ≤ b * k, ∃ x : Fin m → G, ∃ K : Subgroup G,
      DecompWith ⊤ x K ∧ ∀ i, g i ∈ Subgroup.closure (Set.range x) := by
  classical
  obtain ⟨ι, hι, y0, hy0⟩ := exists_bas (G := G)
  have hdvd : ∀ a : G, orderOf a ∣ p ^ b := fun a => hb ▸ Monoid.order_dvd_exponent a
  have hpow : ∀ a : G, ∃ j, orderOf a = p ^ j := fun a => by
    obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp).mp (hdvd a)
    exact ⟨j, hj⟩
  have key : ∀ s : Finset G, ∃ (y : ι → G) (C : Finset ι), IsBas y ∧ C.card ≤ b * s.card ∧
      ∀ a ∈ s, a ∈ Subgroup.closure (y '' ↑C) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨y0, ∅, hy0, by simp, by simp⟩
    | insert a s ha ih =>
      obtain ⟨y, C, hy, hC, hmem⟩ := ih
      obtain ⟨c, hc⟩ := hy.1 a
      have hT : ∃ T : Finset ℕ, T.card ≤ b ∧
          ∀ i, i ∉ C → y i ^ c i ≠ 1 → orderOf (y i) ∈ T := by
        refine ⟨(Finset.Icc 1 b).image (fun j => p ^ j), ?_, fun i _ hne => ?_⟩
        · calc _ ≤ (Finset.Icc 1 b).card := Finset.card_image_le
            _ = b := by simp
        · obtain ⟨j, hjb, hj⟩ := (Nat.dvd_prime_pow hp).mp (hdvd (y i))
          refine Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr ⟨?_, hjb⟩, hj.symm⟩
          rcases Nat.eq_zero_or_pos j with h0 | h0
          · exfalso
            apply hne
            rw [h0, pow_zero, orderOf_eq_one_iff] at hj
            rw [hj, one_zpow]
          · exact h0
      obtain ⟨y', C', hy', hsub, hcard, hagree, hmem'⟩ := absorb hp hpow b y C c hy hT
      refine ⟨y', C', hy', ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem ha]
        nlinarith
      · intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · rw [← hc]; exact hmem'
        · have h1 := hmem z hz
          have himg : y '' ↑C = y' '' ↑C := Set.image_congr (fun i hi => (hagree i hi).symm)
          rw [himg] at h1
          exact Subgroup.closure_mono (Set.image_mono (Finset.coe_subset.mpr hsub)) h1
  obtain ⟨y, C, hy, hC, hmem⟩ := key (Finset.univ.image g)
  refine ⟨C.card, ?_, fun j => y (C.equivFin.symm j), Subgroup.closure (y '' {i | i ∉ C}),
    decomp_of_bas hy C, fun i => ?_⟩
  · calc C.card ≤ b * (Finset.univ.image g).card := hC
      _ ≤ b * k := Nat.mul_le_mul_left _ (by
          simpa using Finset.card_image_le (s := Finset.univ) (f := g))
  · have h1 := hmem (g i) (Finset.mem_image_of_mem g (Finset.mem_univ i))
    have hrange : Set.range (fun j => y (C.equivFin.symm j)) = y '' ↑C := by
      ext z
      constructor
      · rintro ⟨j, rfl⟩
        exact ⟨_, (C.equivFin.symm j).2, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨C.equivFin ⟨i, hi⟩, by simp⟩
    rw [hrange]
    exact h1
