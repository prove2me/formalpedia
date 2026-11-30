-- Prove2me | solution 1 for KStar.Ram.avgCondExp_annihilator
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:34:30.178426+00:00
-- url     : https://prove2.me/submissions/6ed2846b-66f4-4716-905a-252fb08e2413

import Definitions.hex_aa.hex_ae.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_BridgeDefs
import Definitions.hex_0b.hex_89.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_Duality
import Definitions.hex_da.hex_cb.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_Filtration
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
namespace KStar.Ram
open DirichletCharacter
variable {N : ℕ} [NeZero N] (l : ℕ) [Fact l.Prime]
private lemma filt_gcd_eq {t : ℕ} (ht : t ≤ N.factorization l) :
    Nat.gcd N (ordCompl[l] N * l ^ t) = ordCompl[l] N * l ^ t := by
  apply Nat.gcd_eq_right
  calc ordCompl[l] N * l ^ t ∣ ordCompl[l] N * l ^ N.factorization l :=
        Nat.mul_dvd_mul_left _ (pow_dvd_pow _ ht)
    _ = N := by rw [mul_comm]; exact Nat.ordProj_mul_ordCompl_eq_self N l
private lemma filt_mem_ann {t : ℕ} (ht : t ≤ N.factorization l) (ψ : DirichletCharacter ℂ N) :
    ψ ∈ annihilator ℂ (higherUnits N l t : Set (ZMod N)ˣ) ↔ condExp l ψ ≤ t := by
  have hl : l.Prime := Fact.out
  have h1 : ψ ∈ annihilator ℂ (higherUnits N l t : Set (ZMod N)ˣ) ↔
      ψ.conductor ∣ Nat.gcd N (ordCompl[l] N * l ^ t) := by
    rw [← mem_conductorSet_iff_conductor_dvd _ (Nat.gcd_dvd_left _ _), mem_conductorSet_iff,
      factorsThrough_iff_ker_unitsMap (Nat.gcd_dvd_left _ _), mem_annihilator_iff]
    refine forall_congr' fun a => imp_congr Iff.rfl ?_
    rw [MonoidHom.mem_ker, Units.ext_iff]
    simp
  rw [h1, filt_gcd_eq l ht, condExp]
  have hc := ψ.conductor_ne_zero
  have hN' : ordCompl[l] N ≠ 0 := (Nat.ordCompl_pos l (NeZero.ne N)).ne'
  have hp : l ^ t ≠ 0 := pow_ne_zero _ hl.ne_zero
  constructor
  · intro h
    have := (Nat.factorization_le_iff_dvd hc (mul_ne_zero hN' hp)).mpr h l
    rw [Nat.factorization_mul hN' hp] at this
    simpa [Nat.factorization_ordCompl, hl.factorization_pow] using this
  · intro h
    rw [← Nat.ordProj_mul_ordCompl_eq_self ψ.conductor l, mul_comm]
    exact Nat.mul_dvd_mul (Nat.ordCompl_dvd_ordCompl_of_dvd ψ.conductor_dvd_level l)
      (pow_dvd_pow _ h)
private lemma filt_card_ann (H : Subgroup (ZMod N)ˣ) :
    Nat.card (annihilator ℂ (H : Set (ZMod N)ˣ)) = H.index := by
  have : annihilator ℂ (H : Set (ZMod N)ˣ) =
      (MulChar.subgroupOrderIsoSubgroupMulChar (ZMod N) ℂ H).ofDual := by
    ext ψ
    rw [mem_annihilator_iff, MulChar.mem_subgroupOrderIsoSubgroupMulChar_iff]
    rfl
  rw [this, MulChar.card_subgroupOrderIsoSubgroupMulChar]
  rfl
private lemma filt_ann_sup (U H : Subgroup (ZMod N)ˣ) (ψ : DirichletCharacter ℂ N) :
    ψ ∈ annihilator ℂ ((U ⊔ H : Subgroup (ZMod N)ˣ) : Set (ZMod N)ˣ) ↔
      ψ ∈ annihilator ℂ (H : Set (ZMod N)ˣ) ∧ ψ ∈ annihilator ℂ (U : Set (ZMod N)ˣ) := by
  simp only [mem_annihilator_iff, SetLike.mem_coe]
  constructor
  · intro h
    exact ⟨fun a ha => h a (Subgroup.mem_sup_right ha), fun a ha => h a (Subgroup.mem_sup_left ha)⟩
  · rintro ⟨h1, h2⟩ a ha
    obtain ⟨x, hx, y, hy, rfl⟩ := Subgroup.mem_sup.mp ha
    rw [Units.val_mul, map_mul, h2 x hx, h1 y hy, mul_one]
private lemma filt_index {G : Type*} [CommGroup G] [Finite G] (U H : Subgroup G) :
    ((U ⊔ H).index : ℚ) / (H.index : ℚ) = (Nat.card ↥(U ⊓ H) : ℚ) / (Nat.card U : ℚ) := by
  have h1 : H.relIndex U * (U ⊔ H).index = H.index := by
    rw [← Subgroup.relIndex_sup_right U H]
    exact Subgroup.relIndex_mul_index le_sup_right
  have h2 : H.relIndex U * Nat.card ↥(U ⊓ H) = Nat.card U := by
    have h3 : Nat.card ↥(U ⊓ H) = Nat.card ((U ⊓ H).subgroupOf U) :=
      (Nat.card_congr (Subgroup.subgroupOfEquivOfLe inf_le_left).toEquiv).symm
    rw [h3, Subgroup.inf_subgroupOf_left]
    exact Subgroup.index_mul_card _
  have h4 : (H.relIndex U : ℚ) ≠ 0 := by
    have : Nat.card U ≠ 0 := Nat.card_pos.ne'
    rw [← h2] at this
    exact Nat.cast_ne_zero.mpr (left_ne_zero_of_mul this)
  have h5 : ((U ⊔ H).index : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Subgroup.index_ne_zero_of_finite
  have h6 : (Nat.card ↥(U ⊓ H) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [← h1, ← h2]
  push_cast
  field_simp
end KStar.Ram
end

set_option autoImplicit false
open KStar KStar.Ram
open DirichletCharacter
variable {N : ℕ} [NeZero N] (l : ℕ) [Fact l.Prime]
namespace KStar.Ram
theorem _root_.solution (H : Subgroup (ZMod N)ˣ) :
    avgCondExp l (annihilator ℂ (H : Set (ZMod N)ˣ)) =
      ∑ t ∈ Finset.range (N.factorization l),
        (1 - (Nat.card ↥(higherUnits N l t ⊓ H) : ℚ) / (Nat.card (higherUnits N l t) : ℚ)) := by
  classical
  set X := annihilator ℂ (H : Set (ZMod N)ˣ) with hX
  haveI : Fintype X := Fintype.ofFinite X
  have hX0 : (Nat.card X : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hc : ∀ ψ : DirichletCharacter ℂ N, (condExp l ψ : ℚ) =
      ∑ t ∈ Finset.range (N.factorization l),
        (1 - if ψ ∈ annihilator ℂ (higherUnits N l t : Set (ZMod N)ˣ) then (1 : ℚ) else 0) := by
    intro ψ
    have hle : condExp l ψ ≤ N.factorization l :=
      (Nat.factorization_le_iff_dvd ψ.conductor_ne_zero (NeZero.ne N)).mpr ψ.conductor_dvd_level l
    have h1 : ∀ t ∈ Finset.range (N.factorization l),
        (1 - if ψ ∈ annihilator ℂ (higherUnits N l t : Set (ZMod N)ˣ) then (1 : ℚ) else 0) =
          if t < condExp l ψ then 1 else 0 := by
      intro t ht
      have := filt_mem_ann l (Finset.mem_range.mp ht).le ψ
      by_cases h : t < condExp l ψ
      · rw [if_neg (by rw [this]; omega), if_pos h, sub_zero]
      · rw [if_pos (by rw [this]; omega), if_neg h, sub_self]
    rw [Finset.sum_congr rfl h1, Finset.sum_boole]
    have : (Finset.range (N.factorization l)).filter (fun t => t < condExp l ψ) =
        Finset.range (condExp l ψ) := by
      ext t; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [this, Finset.card_range]
  rw [avgCondExp, finsum_eq_sum_of_fintype]
  simp only [hc]
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← filt_index, ← filt_card_ann, ← filt_card_ann H, ← hX, Finset.sum_sub_distrib,
    Finset.sum_boole, sub_div]
  congr 1
  · rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul, mul_one,
      div_self hX0]
  · congr 2
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    refine Nat.card_congr ((Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ X)
      (· ∈ annihilator ℂ (higherUnits N l t : Set (ZMod N)ˣ))).trans
        (Equiv.subtypeEquivRight fun ψ => (filt_ann_sup _ _ ψ).symm))
end KStar.Ram
