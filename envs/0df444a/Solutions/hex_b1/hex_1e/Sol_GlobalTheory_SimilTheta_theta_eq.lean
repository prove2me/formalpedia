-- Prove2me | solution 1 for GlobalTheory.SimilTheta.theta_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T04:50:39.7153+00:00
-- url     : https://prove2.me/submissions/c2f752ff-2808-46fb-a560-66673f6606ba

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
import Theorems.hex_dd.hex_d5.Thm_GlobalTheory_SimilTheta_comp_alMap
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_4b.hex_11.Thm_GlobalTheory_PowUnif_exists_chart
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
theorem _root_.solution {τ : Matrix (Fin g) (Fin g) ℂ} {a b : Fin g → ℂ} {al : Matrix (Fin 4) (Fin 4) ℤ} {m N : ℕ}
    (hth : u.IsFn x.th (thetaChar τ a b)) (bs : Fin N → RR x m) (Th : Fin N → (Fin g → ℂ) → ℂ)
    (hb : ∀ k, FnPw x u (bs k) (Th k)) (k n : Fin 4 → Fin g → ℤ) (ξ : Fin 4 → Pt x)
    (hξ : ∀ r, ξ r = u.ex (tors τ al m k n r))
    (w : LB.Gen (LB.LinComb x.P.L (K := Fin 4 ⊕ Fin 4) (Sum.elim (fun r => (alMap x al r (ξ r)).left)
      (fun c => (Out.powPr x.P.A c).left)) (Sum.elim (fun _ => 1) (fun _ => -(m : ℤ))))) (C : ℂ)
    (hC : ∀ (y : Fin 4 → Fin g → ℂ) (pt : 𝟙_ (Over (Sp ℂ)) ⟶ Out.powObj x.P.A 4), (∀ c, pt ≫ Out.powPr x.P.A c = u.ex (y c)) → ∀ j : Fin 4 ⊕ Fin 4 → x.P.L.ι, (∀ r, ⊤ ≤ (u.ex (∑ c, al r c • y c + tors τ al m k n r)).left ⁻¹ᵁ x.P.L.U (j (Sum.inl r))) → (∀ c, ⊤ ≤ (u.ex (y c)).left ⁻¹ᵁ x.P.L.U (j (Sum.inr c))) → valAt' pt.left (LB.wchart x.P.L (Sum.elim (fun r => (alMap x al r (ξ r)).left) (fun c => (Out.powPr x.P.A c).left)) j) (w.s j).val * Complex.exp (2 * Real.pi * Complex.I * ∑ c, (fun i => (n c i : ℂ)) ⬝ᵥ y c) = C * ((∏ r, u.fr (j (Sum.inl r)) (∑ c, al r c • y c + tors τ al m k n r)) * ∏ c, u.fr (j (Sum.inr c)) (y c) ^ (-(m : ℤ))))
    (Q : (Fin 4 → Fin N) → ℂ)
    (hQ : ∀ (y : (Out.powObj x.P.A 4).left) J, Good x.P.L y J →
      ∏ r, gs (alMap x al r (ξ r)).left y _ (x.th.f (J (alMap x al r (ξ r)).left)) =
        (val w (𝟙 _) y J).val * ∑ I', gs (𝟙 _) y ⊤ (cst (Out.powObj x.P.A 4).hom ⊤ (Q I')) *
          ∏ c, gs (Out.powPr x.P.A c).left y (x.P.L.U (J (Out.powPr x.P.A c).left))
            ((bs (I' c)).f (J (Out.powPr x.P.A c).left)))
    (y : Fin 4 → Fin g → ℂ) :
    simTheta τ a b al m k n y = ∑ I', (C * Q I') * ∏ c, Th (I' c) (y c) := by
  let pt : 𝟙_ (Over (Sp ℂ)) ⟶ Out.powObj x.P.A 4 := (Out.powIsLimit x.P.A 4).lift (Fan.mk _ fun c => u.ex (y c))
  have hy : ∀ c, pt ≫ Out.powPr x.P.A c = u.ex (y c) := fun c =>
    (Out.powIsLimit x.P.A 4).fac (Fan.mk _ fun c => u.ex (y c)) ⟨c⟩
  obtain ⟨p, hp⟩ : ∃ p : Sp ℂ ⟶ (Out.powObj x.P.A 4).left, p = pt.left := ⟨_, rfl⟩
  have e₁ : ∀ c, p ≫ (Out.powPr x.P.A c).left = (u.ex (y c)).left := fun c => by
    rw [hp]; exact congrArg (·.left) (hy c)
  have e₂ : ∀ r, p ≫ (alMap x al r (ξ r)).left = (u.ex (∑ c, al r c • y c + tors τ al m k n r)).left := fun r => by
    rw [hp, hξ]; exact congrArg (·.left) (comp_alMap x u al r _ y pt hy)
  obtain ⟨y₀, ev, hmem, hev⟩ := exists_ev p
  choose J hJ using fun ψ : (Out.powObj x.P.A 4).left ⟶ x.P.A.left => exists_chart x.P.isLB (ψ y₀)
  have m₁ : ∀ c, ⊤ ≤ (u.ex (y c)).left ⁻¹ᵁ x.P.L.U (J (Out.powPr x.P.A c).left) := fun c => by
    rw [← e₁]; exact (hmem _ _ _).1 (hJ _)
  have m₂ : ∀ r, ⊤ ≤ (u.ex (∑ c, al r c • y c + tors τ al m k n r)).left ⁻¹ᵁ
      x.P.L.U (J (alMap x al r (ξ r)).left) := fun r => by
    rw [← e₂]; exact (hmem _ _ _).1 (hJ _)
  have v₁ : ∀ r, ev (gs (alMap x al r (ξ r)).left y₀ _ (x.th.f (J (alMap x al r (ξ r)).left))) =
      thetaChar τ a b (∑ c, al r c • y c + tors τ al m k n r) *
        u.fr (J (alMap x al r (ξ r)).left) (∑ c, al r c • y c + tors τ al m k n r) := fun r => by
    rw [hev _ _ _ _ (hJ _), e₂]; exact hth _ _ (m₂ r)
  have v₂ : ∀ c i, ev (gs (Out.powPr x.P.A c).left y₀ (x.P.L.U (J (Out.powPr x.P.A c).left))
      ((bs i).f (J (Out.powPr x.P.A c).left))) = Th i (y c) * u.fr (J (Out.powPr x.P.A c).left) (y c) ^ m :=
    fun c i => (hev _ _ _ _ (hJ _)).trans (by rw [e₁]; exact hb i _ _ (m₁ c))
  have v₃ : ∀ q : ℂ, ev (gs (𝟙 _) y₀ ⊤ (cst (Out.powObj x.P.A 4).hom ⊤ q)) = q := fun q => by
    refine (hev _ _ _ _ (Set.mem_univ _)).trans ?_
    rw [Category.comp_id]
    exact val_cst p _ (by rw [hp]; exact Over.w pt) q
  have v₄ : ev (val w (𝟙 _) y₀ J).val * Complex.exp (2 * Real.pi * Complex.I * ∑ c, (fun i => (n c i : ℂ)) ⬝ᵥ y c) =
      C * ((∏ r, u.fr (J (alMap x al r (ξ r)).left) (∑ c, al r c • y c + tors τ al m k n r)) *
        ∏ c, u.fr (J (Out.powPr x.P.A c).left) (y c) ^ (-(m : ℤ))) := by
    rw [ev_val hev w (𝟙 _) hJ (Sum.elim (fun r => J (alMap x al r (ξ r)).left) fun c => J (Out.powPr x.P.A c).left)
      (by rintro (r | c) <;> exact congrArg J (Category.id_comp _)) pt.left ((Category.comp_id _).trans hp)]
    exact hC y pt hy _ m₂ m₁
  have h := congrArg ev (hQ y₀ J hJ)
  simp only [map_prod, map_mul, map_sum, v₁, v₂, v₃, Finset.prod_mul_distrib] at h
  have n₁ : (∏ r, u.fr (J (alMap x al r (ξ r)).left) (∑ c, al r c • y c + tors τ al m k n r)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun r _ => u.fr_ne _ _ (m₂ r)
  have n₂ : (∏ c, u.fr (J (Out.powPr x.P.A c).left) (y c) ^ (-(m : ℤ))) *
      ∏ c, u.fr (J (Out.powPr x.P.A c).left) (y c) ^ m = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun c _ => ?_
    rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ (u.fr_ne _ _ (m₁ c)))]
  simp only [← _root_.mul_assoc, ← Finset.sum_mul] at h
  apply mul_right_cancel₀ n₁
  simp only [_root_.mul_assoc C, ← Finset.mul_sum]
  rw [simTheta]
  generalize (∑ I' : Fin 4 → Fin N, Q I' * ∏ c, Th (I' c) (y c)) = S at h ⊢
  generalize (∏ r, u.fr (J (alMap x al r (ξ r)).left) (∑ c, al r c • y c + tors τ al m k n r)) = F₁ at *
  generalize (∏ c, u.fr (J (Out.powPr x.P.A c).left) (y c) ^ (-(m : ℤ))) = F₂ at *
  generalize (∏ c, u.fr (J (Out.powPr x.P.A c).left) (y c) ^ m) = F₃ at *
  generalize Complex.exp (2 * Real.pi * Complex.I * ∑ c, (fun i => (n c i : ℂ)) ⬝ᵥ y c) = e at *
  linear_combination e * h + S * F₃ * v₄ + C * F₁ * S * n₂
end GlobalTheory.SimilTheta
