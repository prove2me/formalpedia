-- Prove2me | solution 2 for GlobalTheory.PairingScheme.weilIs_iff_of_lamEq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-07T20:50:24.033958+00:00
-- url     : https://prove2.me/submissions/b1d80d8a-0f0f-4b03-8c7a-b8a6f57620b1

import Mathlib
import Definitions.hex_0a.hex_11.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_LamLetters
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_db.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsUniversalTorsionPairPolAVStatement
import Definitions.hex_c0.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CubeLBPairingIsoIffWeilPairingCompatibleOverRingStatement
import Definitions.hex_90.hex_42.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsAlternatingSkewNatural
import Definitions.hex_ac.hex_45.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CommutatorPairingsEqOfCubeLBPairingIso
import Theorems.hex_8c.hex_7f.Thm_GlobalTheory_PairingScheme_exists_unitOn
import Theorems.hex_92.hex_76.Thm_GlobalTheory_PairingScheme_comp_pow_eq_one
import Theorems.hex_40.hex_6e.Thm_GlobalTheory_PairingScheme_pull_pow_eq_one
import Theorems.hex_a3.hex_e2.Thm_GlobalTheory_CM_Ell_HasPeriod_unique
import Theorems.hex_b1.hex_ca.Thm_GlobalTheory_CommPairing_weilIs_pull
import Theorems.hex_00.hex_d6.Thm_GlobalTheory_HasQExpansion_unique
import Theorems.hex_29.hex_46.Thm_GlobalTheory_IsHilbertPoly_unique
import Theorems.hex_13.hex_7d.Thm_GlobalTheory_T_cubeLBPairingIso_iff_weilPairingCompatible_over_ring
import Theorems.hex_97.hex_8f.Thm_GlobalTheory_T_exists_universal_torsion_pair_polAV
import Theorems.hex_66.hex_da.Thm_GlobalTheory_UU_CubWeil_unique
import Theorems.hex_b9.hex_2c.Thm_GlobalTheory_WeilCube_weilIs_pull
import Theorems.hex_27.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_unique


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory Formalism.L2.LamCM
open scoped CategoryTheory.Obj ComplexOrder
open GlobalTheory GlobalTheory.CM GlobalTheory.LamF
open GlobalTheory GlobalTheory.PairingScheme
namespace GlobalTheory.PairingScheme
theorem _root_.solution : Out.Laws → ∀ (R : Type) [CommRing R] [IsDedekindDomain R] [CharZero R] (X Y A B : Out.PolAV (Sp R)) (f₁ : X.A ⟶ A.A) (f₂ : Y.A ⟶ A.A) (g₁ : X.A ⟶ B.A) (g₂ : Y.A ⟶ B.A), IsMonHom f₁ → IsMonHom f₂ → IsMonHom g₁ → IsMonHom g₂ → LamEq A.L f₁ f₂ B.L g₁ g₂ → ∀ (T : Over (Sp R)) (k : ℕ) (x : T ⟶ X.A) (y : T ⟶ Y.A) (c : Γ(T.left, ⊤)ˣ), 0 < k → x ^ k = 1 → y ^ k = 1 → (Out.WeilIs A.A A.L k (x ≫ f₁) (y ≫ f₂) c ↔ Out.WeilIs B.A B.L k (x ≫ g₁) (y ≫ g₂) c) := by
  intro hL R _ _ _ X Y A B f₁ f₂ g₁ g₂ hf₁ hf₂ hg₁ hg₂ hlam T k x y c hk hx hy
  have hN : IsLocallyNoetherian (Sp R) := inferInstanceAs (IsLocallyNoetherian (Spec (CommRingCat.of R)))
  obtain ⟨T₀, x₀, y₀, hx₀, hy₀, huniv, hsep⟩ := GlobalTheory.T.exists_universal_torsion_pair_polAV hL R X Y k hk
  obtain ⟨a, ha, -⟩ := (hL.weil (Sp R) A k T₀).1 _ _ (comp_pow_eq_one f₁ hx₀) (comp_pow_eq_one f₂ hy₀)
  obtain ⟨b, hb, -⟩ := (hL.weil (Sp R) B k T₀).1 _ _ (comp_pow_eq_one g₁ hx₀) (comp_pow_eq_one g₂ hy₀)
  have hab : a = b := by
    apply Units.ext
    refine hsep _ _ fun k' _ _ _ β t => ?_
    have hw := (GlobalTheory.T.cubeLBPairingIso_iff_weilPairingCompatible_over_ring hL R X Y A B f₁ f₂ g₁ g₂ hf₁ hf₂ hg₁ hg₂ k' β).1 hlam
    have ha' := CommPairing.weilIs_pull hL.globalFns A.isAb A.isLB t ha
    have hb' := CommPairing.weilIs_pull hL.globalFns B.isAb B.isLB t hb
    obtain ⟨z, hz⟩ := exists_unitOn (K := k') (Units.map t.left.appTop.hom.toMonoidHom a)
    have hx' := pull_pow_eq_one t hx₀
    have hy' := pull_pow_eq_one t hy₀
    rw [← Category.assoc, ← Category.assoc] at ha' hb'
    have h₁ := (hw k (t ≫ x₀) (t ≫ y₀) z hk hx' hy').1 (by rw [hz]; exact ha')
    rw [hz] at h₁
    have h₂ := ((hL.weil (Sp R) B k _).1 _ _ (comp_pow_eq_one g₁ hx') (comp_pow_eq_one g₂ hy')).unique h₁ hb'
    exact congrArg Units.val h₂
  subst hab
  obtain ⟨t, rfl, rfl⟩ := huniv T x y hx hy
  have ha' := CommPairing.weilIs_pull hL.globalFns A.isAb A.isLB t ha
  have hb' := CommPairing.weilIs_pull hL.globalFns B.isAb B.isLB t hb
  rw [← Category.assoc, ← Category.assoc] at ha' hb'
  constructor
  · intro H
    rw [((hL.weil (Sp R) A k _).1 _ _ (comp_pow_eq_one f₁ hx) (comp_pow_eq_one f₂ hy)).unique H ha']
    exact hb'
  · intro H
    rw [((hL.weil (Sp R) B k _).1 _ _ (comp_pow_eq_one g₁ hx) (comp_pow_eq_one g₂ hy)).unique H hb']
    exact ha'
end GlobalTheory.PairingScheme
