-- Prove2me | solution 1 for GlobalTheory.SimilTheta.rho_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T04:50:38.4743+00:00
-- url     : https://prove2.me/submissions/f40671ed-d9dd-42b9-98e9-6855374e4178

import Mathlib
import Definitions.hex_75.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_LevBasis
import Definitions.hex_01.hex_70.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_MemThetaLevelCharDimZero
import Definitions.hex_ce.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_IsSquareDeterminantComparison
import Definitions.hex_21.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_KaRuleK
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_46.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_IsPluriharmonicSiegel
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_86.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsLevelIffAut
import Definitions.hex_d1.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsHolomorphicUniformisationPowerThetaKeyDatu
import Definitions.hex_dd.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_CubeTrivialisationOnUniformisingSpace
import Definitions.hex_d8.hex_88.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsRepresentativesModSimilitudeTransposeStatement
import Definitions.hex_b8.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsHolomorphicCoordSimilitudeThetaProductStatement
import Definitions.hex_e6.hex_60.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ThetaCharLevelOneAndHolomorphicParameterStatement
import Definitions.hex_aa.hex_09.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ThetaGeneratorPullbackMulConstInFramesStatement
import Definitions.hex_64.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SimilitudeGeneratorEqExpInFramesStatement
import Definitions.hex_e5.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ThetaUniformisationFrameEqAutomorphyMulStatement
import Definitions.hex_35.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_MulTransposeEqOfTransposeMulEq
import Definitions.hex_21.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsHolomorphicThetaOfLevelBasis
import Theorems.hex_3e.hex_30.Thm_GlobalTheory_SimilTheta_exists_ev
import Theorems.hex_03.hex_81.Thm_GlobalTheory_SimilTheta_val_cst
import Theorems.hex_fa.hex_f3.Thm_GlobalTheory_SimilTheta_ev_val
import Theorems.hex_ef.hex_ff.Thm_GlobalTheory_SimilTheta_ex_zsmul
import Theorems.hex_dd.hex_d5.Thm_GlobalTheory_SimilTheta_comp_alMap
import Theorems.hex_00.hex_6e.Thm_GlobalTheory_CubeValues_ex_zero
import Theorems.hex_57.hex_2a.Thm_GlobalTheory_PowUnif_ex_zero
import Theorems.hex_4b.hex_11.Thm_GlobalTheory_PowUnif_exists_chart
import Theorems.hex_94.hex_4b.Thm_GlobalTheory_PowUnif_one_left
import Theorems.hex_d3.hex_7d.Thm_GlobalTheory_SimilTheta_lat_sum
import Theorems.hex_36.hex_4f.Thm_GlobalTheory_SimilTheta_lat_zsmul
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
open GlobalTheory.KeyPow GlobalTheory.KeyKa
noncomputable section
open GlobalTheory GlobalTheory.SimilTheta
variable {g : ℕ} (x : KeyIn ℂ) (u : HolUnif x.P.A x.P.L g)
namespace GlobalTheory.SimilTheta
theorem _root_.solution {τ : Matrix (Fin g) (Fin g) ℂ} {a b : Fin g → ℂ} {al : Matrix (Fin 4) (Fin 4) ℤ} {m : ℕ} (hm : 1 ≤ m)
    (hrig : u.IsRig x.rig) (hlat : ∀ k n, lat τ k n ∈ u.Λ)
    (hfr : ∀ (k n : Fin g → ℤ) (i : x.P.L.ι) (z : Fin g → ℂ), ⊤ ≤ (u.ex z).left ⁻¹ᵁ x.P.L.U i →
      u.fr i z = aut τ a b k n z * u.fr i (z + lat τ k n))
    (k n : Fin 4 → Fin g → ℤ) (ξ : Fin 4 → Pt x)
    (hξ : ∀ r, ξ r = u.ex (tors τ al m k n r))
    (mu : LB.Gen (LB.LinComb x.P.L (K := Fin 2) ![((𝟙 x.P.A) ^ m).left, 𝟙 x.P.A.left] ![1, -(m : ℤ) ^ 2])) (D : ℂ)
    (hD : ∀ (z : Fin g → ℂ) (j : Fin 2 → x.P.L.ι), ⊤ ≤ (u.ex ((m : ℤ) • z)).left ⁻¹ᵁ x.P.L.U (j 0) → ⊤ ≤ (u.ex z).left ⁻¹ᵁ x.P.L.U (j 1) → valAt' (u.ex z).left (LB.wchart x.P.L ![((𝟙 x.P.A) ^ m).left, 𝟙 x.P.A.left] j) (mu.s j).val = D * (u.fr (j 0) ((m : ℤ) • z) * u.fr (j 1) z ^ (-(m : ℤ) ^ 2)))
    (w : LB.Gen (LB.LinComb x.P.L (K := Fin 4 ⊕ Fin 4) (Sum.elim (fun r => (alMap x al r (ξ r)).left)
      (fun c => (Out.powPr x.P.A c).left)) (Sum.elim (fun _ => 1) (fun _ => -(m : ℤ))))) (C : ℂ)
    (hC : ∀ (y : Fin 4 → Fin g → ℂ) (pt : 𝟙_ (Over (Sp ℂ)) ⟶ Out.powObj x.P.A 4), (∀ c, pt ≫ Out.powPr x.P.A c = u.ex (y c)) → ∀ j : Fin 4 ⊕ Fin 4 → x.P.L.ι, (∀ r, ⊤ ≤ (u.ex (∑ c, al r c • y c + tors τ al m k n r)).left ⁻¹ᵁ x.P.L.U (j (Sum.inl r))) → (∀ c, ⊤ ≤ (u.ex (y c)).left ⁻¹ᵁ x.P.L.U (j (Sum.inr c))) → valAt' pt.left (LB.wchart x.P.L (Sum.elim (fun r => (alMap x al r (ξ r)).left) (fun c => (Out.powPr x.P.A c).left)) j) (w.s j).val * Complex.exp (2 * Real.pi * Complex.I * ∑ c, (fun i => (n c i : ℂ)) ⬝ᵥ y c) = C * ((∏ r, u.fr (j (Sum.inl r)) (∑ c, al r c • y c + tors τ al m k n r)) * ∏ c, u.fr (j (Sum.inr c)) (y c) ^ (-(m : ℤ))))
    (rho : ℂ)
    (hrho : ∀ (p : (𝟙_ (Over (Sp ℂ))).left) J, Good x.P.L p J →
      val mu (eSec x.P.A) p J = val x.rig (𝟙 _) p J ^ (1 - (m : ℤ) ^ 2) ∧
      (val w (eSec (Out.powObj x.P.A 4)) p J ^ (m ^ 2) * ∏ r, val mu (ξ r).left p J).val =
        gs (𝟙_ (Over (Sp ℂ))).hom p ⊤ (cst (𝟙 (Sp ℂ)) ⊤ rho) * (val x.rig (𝟙 _) p J ^ (4 - 4 * (m : ℤ) ^ 3)).val) :
    rho * ∏ r, aut τ a b (∑ c, al r c • k c) (∑ c, al r c • n c) 0 = C ^ (m ^ 2) := by
  obtain ⟨p, hp⟩ : ∃ p : Sp ℂ ⟶ (𝟙_ (Over (Sp ℂ))).left, p = 𝟙 (Sp ℂ) := ⟨_, rfl⟩
  have hp' : ∀ {X : Scheme.{0}} (f : (𝟙_ (Over (Sp ℂ))).left ⟶ X), p ≫ f = f := fun f => by
    rw [hp]; exact Category.id_comp f
  obtain ⟨y₀, ev, hmem, hev⟩ := exists_ev p
  choose J hJ using fun ψ : (𝟙_ (Over (Sp ℂ))).left ⟶ x.P.A.left => exists_chart x.P.isLB (ψ y₀)
  obtain ⟨h₁, h₂⟩ := hrho y₀ J hJ
  have mem : ∀ z, ⊤ ≤ (u.ex z).left ⁻¹ᵁ x.P.L.U (J (u.ex z).left) := fun z => by
    have := (hmem _ _ _).1 (hJ (u.ex z).left)
    rwa [hp'] at this
  have e0 : (u.ex 0).left = eSec x.P.A := by rw [CubeValues.ex_zero]; exact PowUnif.one_left
  have hmc : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have et : ∀ r, (m : ℤ) • tors τ al m k n r = lat τ (∑ c, al r c • k c) (∑ c, al r c • n c) := fun r => by
    rw [tors, lat_sum, natCast_zsmul, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_inv_cancel₀ hmc, one_smul]
    simp only [lat_zsmul]
  have em : ∀ z, (u.ex z).left ≫ ((𝟙 x.P.A) ^ m).left = (u.ex ((m : ℤ) • z)).left := fun z => by
    rw [ex_zsmul, zpow_natCast, ← Over.comp_left, MonObj.comp_pow, Category.comp_id]

  have vr : ev (val x.rig (𝟙 _) y₀ J).val = u.fr (J (u.ex 0).left) 0 := by
    rw [ev_val hev x.rig (𝟙 _) hJ (fun _ => J (u.ex 0).left)
      (fun _ => congrArg J ((Category.id_comp _).trans e0.symm)) (𝟙 (Sp ℂ)) ((Category.comp_id _).trans hp)]
    refine (hrig (fun _ => J (u.ex 0).left) fun q hq => Set.mem_iInter.2 fun _ => ?_).symm
    have := mem 0 hq
    rw [← e0]
    exact this
  have vm : ∀ z, u.ex ((m : ℤ) • z) = u.ex 0 → ev (val mu (u.ex z).left y₀ J).val =
      D * (u.fr (J (u.ex 0).left) ((m : ℤ) • z) * u.fr (J (u.ex z).left) z ^ (-(m : ℤ) ^ 2)) := fun z hz => by
    rw [ev_val hev mu (u.ex z).left hJ ![J (u.ex 0).left, J (u.ex z).left] (fun i => by
      fin_cases i
      · exact congrArg J ((em z).trans (congrArg (·.left) hz))
      · exact congrArg J (Category.comp_id _)) (u.ex z).left (hp' _)]
    exact hD z _ (by rw [hz]; exact mem 0) (mem z)
  have evz : ∀ (s : ((𝟙_ (Over (Sp ℂ))).left.presheaf.stalk y₀)ˣ) (i : ℤ), ev (s ^ i).val = ev s.val ^ i := fun s i => by
    have := congrArg Units.val (map_zpow (Units.map (ev : _ →* ℂ)) s i)
    rw [Units.val_zpow_eq_zpow_val] at this
    exact this
  have f0 : u.fr (J (u.ex 0).left) 0 ≠ 0 := u.fr_ne _ _ (mem 0)
  have hD1 : D = 1 := by
    have h := congrArg (fun s => ev (Units.val s)) h₁
    simp only [evz, vr] at h
    rw [← e0, vm 0 (by rw [smul_zero]), smul_zero, sub_eq_add_neg, zpow_add₀ f0, zpow_one] at h
    exact mul_right_cancel₀ (mul_ne_zero f0 (zpow_ne_zero _ f0)) (h.trans (_root_.one_mul _).symm)
  have vw : ev (val w (eSec (Out.powObj x.P.A 4)) y₀ J).val =
      C * ((∏ r, u.fr (J (u.ex (tors τ al m k n r)).left) (tors τ al m k n r)) *
        ∏ _c : Fin 4, u.fr (J (u.ex 0).left) 0 ^ (-(m : ℤ))) := by
    have hy : ∀ c : Fin 4, (1 : 𝟙_ (Over (Sp ℂ)) ⟶ Out.powObj x.P.A 4) ≫ Out.powPr x.P.A c =
        u.ex ((0 : Fin 4 → Fin g → ℂ) c) := fun c => by
      rw [MonObj.one_comp, Pi.zero_apply, CubeValues.ex_zero]
    have e1 : (1 : 𝟙_ (Over (Sp ℂ)) ⟶ Out.powObj x.P.A 4).left = eSec (Out.powObj x.P.A 4) := PowUnif.one_left
    have ez : ∀ r, ∑ c, al r c • (0 : Fin 4 → Fin g → ℂ) c + tors τ al m k n r = tors τ al m k n r := fun r => by
      simp
    rw [ev_val hev w (eSec (Out.powObj x.P.A 4)) hJ
      (Sum.elim (fun r => J (u.ex (tors τ al m k n r)).left) fun _ => J (u.ex 0).left) (by
        rintro (r | c)
        · refine congrArg J ?_
          have := congrArg (·.left) (comp_alMap x u al r (tors τ al m k n r) 0 1 hy)
          rw [ez, ← hξ] at this
          rw [← e1, ← hξ]
          exact this
        · refine congrArg J ?_
          rw [← e1]
          exact congrArg (·.left) (hy c)) (1 : 𝟙_ (Over (Sp ℂ)) ⟶ Out.powObj x.P.A 4).left ((hp' _).trans e1.symm)]
    have := hC 0 1 hy (Sum.elim (fun r => J (u.ex (tors τ al m k n r)).left) fun _ => J (u.ex 0).left)
      (fun r => by rw [ez]; exact mem _) (fun c => mem 0)
    simp only [ez, Pi.zero_apply, dotProduct_zero, Finset.sum_const_zero, mul_zero, Complex.exp_zero, _root_.mul_one] at this
    simpa only [smul_zero, Finset.sum_const_zero, zero_add, Sum.elim_inl, Sum.elim_inr] using this
  have vc : ev (gs (𝟙_ (Over (Sp ℂ))).hom y₀ ⊤ (cst (𝟙 (Sp ℂ)) ⊤ rho)) = rho := by
    refine (hev _ _ _ _ (Set.mem_univ _)).trans ?_
    rw [hp']
    exact val_cst (𝟙 _) (𝟙 _) (Category.comp_id _) rho
  have vx : ∀ r, aut τ a b (∑ c, al r c • k c) (∑ c, al r c • n c) 0 * ev (val mu (ξ r).left y₀ J).val =
      u.fr (J (u.ex 0).left) 0 *
        (u.fr (J (u.ex (tors τ al m k n r)).left) (tors τ al m k n r) ^ (m ^ 2))⁻¹ := fun r => by
    rw [hξ, vm _ (by rw [et, (u.ker _).2 (hlat _ _), CubeValues.ex_zero]), hD1, _root_.one_mul, et,
      hfr (∑ c, al r c • k c) (∑ c, al r c • n c) _ 0 (mem 0), zero_add, zpow_neg, ← Nat.cast_pow, zpow_natCast,
      _root_.mul_assoc]
  have h := congrArg ev h₂
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.coe_prod, map_mul, map_pow, map_prod, evz, vr, vc, vw] at h
  have hx := Finset.prod_congr (s₁ := Finset.univ) rfl fun r _ => vx r
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.prod_inv_distrib,
    Finset.prod_pow] at hx h
  have n₁ : (∏ r, u.fr (J (u.ex (tors τ al m k n r)).left) (tors τ al m k n r)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun r _ => u.fr_ne _ _ (mem _)
  generalize (∏ r, u.fr (J (u.ex (tors τ al m k n r)).left) (tors τ al m k n r)) = F at *
  generalize u.fr (J (u.ex 0).left) 0 = f at *
  generalize (∏ r, aut τ a b (∑ c, al r c • k c) (∑ c, al r c • n c) 0) = A at *
  generalize (∏ r, ev (val mu (ξ r).left y₀ J).val) = M at *
  have e : f ^ (4 - 4 * (m : ℤ) ^ 3) = ((f ^ (-(m : ℤ))) ^ 4) ^ (m ^ 2) * f ^ 4 := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add₀ f0]
    congr 1
    push_cast
    ring
  apply mul_right_cancel₀ (zpow_ne_zero (4 - 4 * (m : ℤ) ^ 3) f0)
  have hF : F ^ (m ^ 2) * (F ^ (m ^ 2))⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero _ n₁)
  rw [mul_pow, mul_pow] at h
  rw [mul_right_comm, ← h, e]
  linear_combination (C ^ m ^ 2 * F ^ m ^ 2 * ((f ^ (-(m : ℤ))) ^ 4) ^ m ^ 2) * hx +
    (C ^ m ^ 2 * ((f ^ (-(m : ℤ))) ^ 4) ^ m ^ 2 * f ^ 4) * hF
end GlobalTheory.SimilTheta
