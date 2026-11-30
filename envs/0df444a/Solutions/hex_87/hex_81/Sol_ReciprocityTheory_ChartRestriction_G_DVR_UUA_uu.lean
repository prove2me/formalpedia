-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.DVR.UUA.uu
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T22:36:51.21596+00:00
-- url     : https://prove2.me/submissions/f066e5cc-5da9-43e7-a922-6d38badeed15

import Definitions.hex_f2.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamEqZero
import Definitions.hex_39.hex_d4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExistsFamRep
import Definitions.hex_5e.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_VRatioGtStatement
import Definitions.hex_6f.hex_b9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExistsCeil
import Definitions.hex_8c.hex_25.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_RepsXSt
import Theorems.hex_53.hex_d2.Thm_ReciprocityTheory_ChartRestriction_G_DVR_UUA_uu_of
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
attribute [local instance] Over.cartesianMonoidalCategory
namespace ReciprocityTheory.ChartRestriction.G.DVR.UUA
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor TWO TWM SectionScalarValuation IsLocalRing QForm
private theorem repsX_statement : RepsXSt := by
  intro X _ _ _ k hk
  set b := Module.finBasis ℤ X
  have hk0 : (0 : ℤ) < k := by exact_mod_cast hk
  refine ⟨fun a => b.equivFun.symm fun i => ((a i : ℕ) : ℤ), ?_, ?_, ?_⟩
  · intro χ
    refine ⟨fun i => ⟨(b.equivFun χ i % k).toNat, ?_⟩, b.equivFun.symm fun i => b.equivFun χ i / k, ?_⟩
    · have h1 := Int.emod_nonneg (b.equivFun χ i) hk0.ne'
      have h2 := Int.emod_lt_of_pos (b.equivFun χ i) hk0
      omega
    · apply b.equivFun.injective
      ext i
      simp only [map_add, map_nsmul, LinearEquiv.apply_symm_apply, Pi.add_apply, Pi.smul_apply, nsmul_eq_mul]
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hk0.ne')]
      first
        | exact Int.emod_add_mul_ediv _ _
        | exact Int.emod_add_ediv _ _
        | (rw [Int.emod_def]; ring)
        | (have := Int.mul_ediv_add_emod (b.equivFun χ i) (k : ℤ); linarith)
  · intro a a' mu mu' h
    funext i
    have h' := congrArg (fun x => b.equivFun x i) h
    simp only [map_add, map_nsmul, LinearEquiv.apply_symm_apply, Pi.add_apply, Pi.smul_apply,
      nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply] at h'
    have e1 : ((a i : ℕ) : ℤ) = (((a i : ℕ) : ℤ) + k * b.equivFun mu i) % k := by
      rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by positivity) (by exact_mod_cast (a i).isLt)]
    have e2 : ((a' i : ℕ) : ℤ) = (((a' i : ℕ) : ℤ) + k * b.equivFun mu' i) % k := by
      rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by positivity) (by exact_mod_cast (a' i).isLt)]
    have e3 : ((a i : ℕ) : ℤ) = ((a' i : ℕ) : ℤ) := by rw [e1, e2, h']
    exact Fin.ext (by exact_mod_cast e3)
  · intro x y h
    rw [← Nat.cast_smul_eq_nsmul ℤ, ← Nat.cast_smul_eq_nsmul ℤ] at h
    exact smul_right_injective X hk0.ne' h
private theorem ceil_statement : CeilSt := by
  intro F _ v π hπ hF q
  classical
  have hfin : ∀ x : F, x ≠ 0 → ∃ t : ℚ, (t : WithTop ℚ) = v x := fun x hx =>
    WithTop.ne_top_iff_exists.mp (v.top_iff.not.mpr hx)
  have hπ1 : v π = ((1 : ℚ) : WithTop ℚ) := by rw [hπ, WithTop.coe_one]
  have hπ0 : π ≠ 0 := by
    intro h
    rw [h, v.map_zero] at hπ
    first
      | simp at hπ
      | exact absurd hπ (by rw [← WithTop.coe_one]; exact WithTop.top_ne_coe)
  have hpow : ∀ (x : F) (t : ℚ) (k : ℕ), v x = t → v (x ^ k) = ((k * t : ℚ) : WithTop ℚ) := by
    intro x t k ht
    rw [v.map_pow, ht, ← WithTop.coe_nsmul, nsmul_eq_mul]
  have hinv : ∀ x : F, x ≠ 0 → ∀ t : ℚ, v x = t → v x⁻¹ = ((-t : ℚ) : WithTop ℚ) := by
    intro x hx t ht
    obtain ⟨s, hs⟩ := hfin x⁻¹ (inv_ne_zero hx)
    have h1 : v (x * x⁻¹) = 0 := by rw [mul_inv_cancel₀ hx, v.map_one]
    rw [v.map_mul, ht, ← hs, ← WithTop.coe_add] at h1
    have h2 : t + s = 0 := by exact_mod_cast h1
    rw [← hs]
    congr 1
    linarith
  have hvz : ∀ m : ℤ, v (π ^ m) = ((m : ℚ) : WithTop ℚ) := by
    intro m
    rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
    · rw [zpow_natCast, hpow π 1 k hπ1]
      congr 1
      push_cast
      ring
    · rw [zpow_neg, zpow_natCast, hinv _ (pow_ne_zero _ hπ0) _ (hpow π 1 k hπ1)]
      congr 1
      push_cast
      ring
  rcases hF with hac | ⟨d, hd, hval⟩
  · obtain ⟨l, hl⟩ := IsAlgClosed.exists_pow_nat_eq (π ^ q.num) q.den_pos
    have hl0 : l ≠ 0 := by
      intro h
      rw [h, zero_pow q.den_pos.ne'] at hl
      exact zpow_ne_zero _ hπ0 hl.symm
    obtain ⟨t, ht⟩ := hfin l hl0
    have h1 := hpow l t q.den ht.symm
    rw [hl, hvz] at h1
    have h2 : (q.num : ℚ) = q.den * t := by exact_mod_cast h1
    have h3 : t = q := by
      have hd0 : (q.den : ℚ) ≠ 0 := by positivity
      rw [← Rat.num_div_den q, h2]
      field_simp
    refine ⟨l, hl0, fun x => ?_⟩
    rw [← ht, h3]
  · have hd0 : (0 : ℚ) < d := by exact_mod_cast hd
    have hd0' : (d : ℚ) ≠ 0 := hd0.ne'
    let P : ℤ → Prop := fun n =>
      (∃ x : F, x ≠ 0 ∧ v x = (((n : ℚ) / d : ℚ) : WithTop ℚ)) ∧ q ≤ (n : ℚ) / d
    obtain ⟨n0, ⟨⟨l, hl0, hl⟩, hq⟩, hmin⟩ := Int.exists_least_of_bdd (P := P)
      ⟨⌊q * d⌋, fun z hz => by
        have h4 := hz.2
        rw [le_div_iff₀ hd0] at h4
        have h5 : (⌊q * d⌋ : ℚ) ≤ z := le_trans (Int.floor_le _) h4
        exact_mod_cast h5⟩
      ⟨⌈q⌉ * d, ⟨π ^ ⌈q⌉, zpow_ne_zero _ hπ0, by
          rw [hvz]
          congr 1
          push_cast
          field_simp⟩, by
        push_cast
        rw [mul_div_assoc, div_self hd0', _root_.mul_one]
        exact Int.le_ceil q⟩
    refine ⟨l, hl0, fun x => ⟨fun hx => ?_, fun hx => le_trans ?_ hx⟩⟩
    · by_cases hx0 : x = 0
      · rw [hx0, v.map_zero]
        exact le_top
      · obtain ⟨m, hm⟩ := hval x hx0
        have hPm : P m := ⟨⟨x, hx0, hm⟩, by rw [hm] at hx; exact_mod_cast hx⟩
        have h6 := hmin m hPm
        have h6' : (n0 : ℚ) ≤ m := by exact_mod_cast h6
        have h7 : (n0 : ℚ) / d ≤ (m : ℚ) / d := by gcongr
        rw [hl, hm]
        exact_mod_cast h7
    · rw [hl]
      exact_mod_cast hq
end ReciprocityTheory.ChartRestriction.G.DVR.UUA
end
end

set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.UUA
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor TWO TWM SectionScalarValuation IsLocalRing QForm
namespace ReciprocityTheory.ChartRestriction.G.DVR.UUA
theorem _root_.solution (hL : Laws) (hT : TwistBaseChangeStatement) : UUStatement := by
  exact uu_of hL.globalFns hT repsX_statement ceil_statement
end ReciprocityTheory.ChartRestriction.G.DVR.UUA
