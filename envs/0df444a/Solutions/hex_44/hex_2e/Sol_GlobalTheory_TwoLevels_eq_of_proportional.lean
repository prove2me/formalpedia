-- Prove2me | solution 1 for GlobalTheory.TwoLevels.eq_of_proportional
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T06:06:30.711239+00:00
-- url     : https://prove2.me/submissions/8bc6b3c7-582f-4a42-8ea7-c39c4957486e

import Mathlib
import Definitions.hex_23.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PullChartIsLB
import Definitions.hex_23.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsVVGenOfIsThetaFamily
import Definitions.hex_4d.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsIndepSections
import Definitions.hex_26.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsNeZeroHalfStandardAltFormConstOfExponentOn
import Definitions.hex_8b.hex_31.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_LevelBasisEqOfSameThetaPt
import Theorems.hex_3f.hex_56.Thm_GlobalTheory_TwoLevels_labelSymp_eq
import Theorems.hex_f2.hex_7c.Thm_GlobalTheory_TwoLevels_labelSymp_swap
import Theorems.hex_6e.hex_34.Thm_GlobalTheory_end_eq_zero_of_quad_const_on_cosets
import Theorems.hex_a8.hex_67.Thm_GlobalTheory_exists_eq_nsmul_of_nsmul_eq_zero_zmod
import Theorems.hex_1f.hex_42.Thm_GlobalTheory_isUnit_two_zmod_pow
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_fe.hex_d6.Thm_P2M_GlobalTheory_injective_toBilin__stdSymp_72460e679dab
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ZH
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.TwoLevels
open ReciprocityTheory.ChartRestriction.G.Out ThetaCoord CommPairing GlobalLift VVRank
namespace GlobalTheory.TwoLevels
theorem _root_.solution {R : Type} [CommRing R] [IsDomain R] {g n j N' : ℕ} (hn : Odd n) (hN : N' = n ^ j)
    {ζ : Rˣ} (hζ : IsPrimitiveRoot ζ (N' ^ 2))
    (σ : (Fin (2 * g) → ZMod (N' ^ 2)) →ₗ[ZMod (N' ^ 2)] (Fin (2 * g) → ZMod (N' ^ 2)))
    (hσ : ∀ a b, labelSymp (σ a) (σ b) = labelSymp a b) (hm : ∀ a, N' • σ a = N' • a)
    (v : (Fin (2 * g) → ZMod (N' ^ 2)) → R) (u u' : Rˣ) (hu : ∀ a, u * v (σ a) = u' * v a)
    (hr : ∀ a b, v a = (ζ ^ thetaRelExp N' 1 a b : Rˣ) * v (a + N' • b))
    (hs : ∀ c, ∃ d, v (c + n • d) ≠ 0) (a : Fin (2 * g) → ZMod (N' ^ 2)) : σ a = a := by
  have ho : Odd N' := hN ▸ hn.pow
  have : NeZero (N' ^ 2) := ⟨ho.pow.pos.ne'⟩
  let ω := Matrix.toBilin' (Matrix.of fun i j => ((stdSymp g i j : ℤ) : ZMod (N' ^ 2)))
  let S := σ - LinearMap.id
  have hb : ∀ a, ∃ b, S a = N' • b := fun a => by
    have h : N' • S a = 0 := by
      rw [LinearMap.sub_apply, LinearMap.id_apply, smul_sub, hm, sub_self]
    choose b hb using fun i => exists_eq_nsmul_of_nsmul_eq_zero_zmod ho.pos.ne' le_rfl (S a i) (congrFun h i)
    exact ⟨b, funext hb⟩
  have e : ∀ a, σ a = a + S a := fun a => by simp [S]
  have sw : ∀ a b, ω a b = -ω b a := fun a b => by
    rw [← labelSymp_eq, ← labelSymp_eq, labelSymp_swap]
  have hS : ∀ a b, ω (S a) b = ω (S b) a := fun a b => by
    have h := hσ a b
    rw [labelSymp_eq, labelSymp_eq, e, e] at h
    have h₀ : ω (S a) (S b) = 0 := by
      obtain ⟨x, hx⟩ := hb a
      obtain ⟨y, hy⟩ := hb b
      rw [hx, hy, map_nsmul, map_nsmul, LinearMap.smul_apply, ← mul_smul, ← sq, nsmul_eq_mul, ZMod.natCast_self,
        zero_mul]
    change ω _ _ = ω _ _ at h
    simp only [map_add, LinearMap.add_apply] at h
    rw [sw (S b)]
    linear_combination h - h₀
  let q : (Fin (2 * g) → ZMod (N' ^ 2)) → ZMod (N' ^ 2) := fun a => (((N' ^ 2 + 1) / 2 : ℕ) : ZMod (N' ^ 2)) * ω a (S a)
  have h₁ : ∀ a, v a ≠ 0 → ζ ^ (q a).val * u' = u := fun a ha => by
    obtain ⟨b, hb⟩ := hb a
    have h := hr a b
    rw [thetaRelExp, one_pow, Nat.one_mul, ← hb, ← e, labelSymp_eq] at h
    refine Units.ext (mul_right_cancel₀ ha ?_)
    rw [Units.val_mul, _root_.mul_assoc, ← hu, mul_left_comm]
    exact congrArg _ h.symm
  obtain ⟨d₀, hd₀⟩ := hs 0
  have h0 : S = 0 := end_eq_zero_of_quad_const_on_cosets (isUnit_two_zmod_pow ho 2) (r := (n : ZMod (N' ^ 2)))
    ⟨j * 2, by rw [← Nat.cast_pow, pow_mul, ← hN, ZMod.natCast_self]⟩ ω (injective_toBilin'_stdSymp g) S hS (-1) q
    (fun x => by
      have : (2 : ZMod (N' ^ 2)) * (((N' ^ 2 + 1) / 2 : ℕ) : ZMod (N' ^ 2)) = 1 := by
        rw [show (2 : ZMod (N' ^ 2)) = ((2 : ℕ) : ZMod (N' ^ 2)) from Nat.cast_ofNat.symm, ← Nat.cast_mul,
          Nat.mul_div_cancel' ho.pow.add_one.two_dvd, Nat.cast_add,
          ZMod.natCast_self, zero_add, Nat.cast_one]
      rw [← _root_.mul_assoc, this, sw x]; simp)
    {t | v t ≠ 0}
    (fun x => by
      obtain ⟨d, hd⟩ := hs x
      exact ⟨_, hd, -d, by rw [Nat.cast_smul_eq_nsmul, smul_neg, add_neg_cancel_right]⟩)
    (q (0 + n • d₀))
    (fun t ht => ZMod.val_injective _ (hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
      (mul_right_cancel ((h₁ t ht).trans (h₁ _ hd₀).symm))))
  rw [e, h0, LinearMap.zero_apply, add_zero]
end GlobalTheory.TwoLevels
