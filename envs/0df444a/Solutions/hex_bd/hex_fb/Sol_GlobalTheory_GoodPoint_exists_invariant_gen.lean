-- Prove2me | solution 1 for GlobalTheory.GoodPoint.exists_invariant_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T08:38:39.048529+00:00
-- url     : https://prove2.me/submissions/1f353cee-b067-4dc4-8718-c8a9083d85aa

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_05.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_InvariantFunctionsDescend
import Definitions.hex_e5.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ForallGeometricallyIntegralOfSmoothOfGeometrical
import Definitions.hex_d5.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueDescendOfTorsionInvariant
import Definitions.hex_0e.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GoodPtOfIrredOfMulPull
import Theorems.hex_55.hex_b6.Thm_GlobalTheory_GoodPoint_exists_ratio
import Theorems.hex_e6.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_DVR_mulGen_isGen
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ef.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_gen
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.GoodPoint
variable {Y S₀ : Scheme.{0}} {L : LB Y} {G : Type} [CommGroup G]
namespace GlobalTheory.GoodPoint
theorem _root_.solution (hL : L.IsLB) (t : G → (Y ⟶ Y)) (t₁ : t 1 = 𝟙 Y)
    (tm : ∀ a b, t a ≫ t b = t (a * b)) (p : Y ⟶ S₀) (tp : ∀ a, t a ≫ p = p)
    (hp : Function.Surjective p.appTop.hom) (M : Y ⟶ Y) (n : ℕ) (tM : ∀ a, t a ≫ M = M ≫ t (a ^ n)) (x : G)
    (u : LB.Gen (LB.LinComb L (K := Fin 2) (fun k => M ≫ ![t (x ^ n), 𝟙 Y] k) ![1, -1])) (hu : u.IsGen) :
    ∃ U : LB.Gen (LB.LinComb L (K := Fin 2) (fun k => M ≫ ![t ((x ^ n) ^ n), 𝟙 Y] k) ![1, -1]), U.IsGen ∧
      ∀ w, w ^ n = 1 → ∀ y J, Good L y J → val U (t w) y J = val U (𝟙 Y) y J := by
  have hc : ∀ w, w ^ n = 1 → ∃ c : Γ(S₀, ⊤), ∀ (Z : Scheme.{0}) (r : Z ⟶ Y) (z : Z) (J), Good L z J →
      (val u (r ≫ t w) z J).val = gs (r ≫ p) z ⊤ c * (val u r z J).val := fun w hw => by
    obtain ⟨u', hu', hv⟩ := exists_gen hL (φ' := fun k => M ≫ ![t (x ^ n), 𝟙 Y] k) (ε' := ![1, -1])
      (fun U _ h => by simp only [← Category.assoc, tM, hw, t₁, Category.comp_id])
      (LB.pullGen L _ _ u (t w)) (DVR.pullGen_isGen _ _ _ _ hu _)
    obtain ⟨c, hc⟩ := exists_ratio hL p hp hu' hu
    exact ⟨c, fun Z r z J hJ => by rw [← hc Z r z J hJ, hv Z r z J hJ, val_pull hJ]⟩
  have ind : ∀ i : ℕ, ∃ U : LB.Gen (LB.LinComb L (K := Fin 2) (fun k => M ≫ ![t ((x ^ n) ^ i), 𝟙 Y] k) ![1, -1]),
      U.IsGen ∧ ∀ (w : G) (c : Γ(S₀, ⊤)), (∀ (Z : Scheme.{0}) (r : Z ⟶ Y) (z : Z) (J), Good L z J →
        (val u (r ≫ t w) z J).val = gs (r ≫ p) z ⊤ c * (val u r z J).val) →
        ∀ y J, Good L y J → (val U (t w) y J).val = gs p y ⊤ c ^ i * (val U (𝟙 Y) y J).val := by
    intro i
    induction i with
    | zero =>
      obtain ⟨U, hU, hv⟩ := exists_gen hL (φ' := fun k => M ≫ ![t ((x ^ n) ^ 0), 𝟙 Y] k) (ε' := ![1, -1])
        (fun U _ h => by simp [Fin.prod_univ_succ, t₁]) (LB.oneGen L (Y := Y))
        (fun i j => (map_one _).trans ((congrArg₂ (· * ·) (Fintype.prod_empty _) (map_one _)).trans
          (_root_.mul_one _)).symm)
      exact ⟨U, hU, fun w c _ y J hJ => by rw [hv _ _ y J hJ, hv _ _ y J hJ, val_one, val_one]; simp⟩
    | succ i ih =>
      obtain ⟨U, hU, hv⟩ := ih
      obtain ⟨U', hU', hv'⟩ := exists_gen hL (φ' := fun k => M ≫ ![t ((x ^ n) ^ (i + 1)), 𝟙 Y] k) (ε' := ![1, -1])
        (fun U _ h => by
          have e : (x ^ i) ^ n = (x ^ n) ^ i := pow_right_comm _ _ _
          simp [Fin.prod_univ_succ, Fintype.prod_sum_type, reassoc_of% (tM (x ^ i)), tM, tm, e, pow_succ, mul_comm])
        (LB.mulGen L _ _ _ _ U (LB.pullGen L _ _ u (t (x ^ i))))
        (DVR.mulGen_isGen _ _ _ _ _ _ _ hU (DVR.pullGen_isGen _ _ _ _ hu _))
      refine ⟨U', hU', fun w c hw y J hJ => ?_⟩
      have e : t w ≫ t (x ^ i) = t (x ^ i) ≫ t w := by rw [tm, tm, mul_comm]
      rw [hv' _ _ y J hJ, hv' _ _ y J hJ, val_mul hJ, val_mul hJ, val_pull hJ, val_pull hJ, Units.val_mul,
        Units.val_mul, hv w c hw y J hJ, e, hw _ _ y J hJ, tp, Category.id_comp]
      ring
  obtain ⟨U, hU, hv⟩ := ind n
  refine ⟨U, hU, fun w hw y J hJ => Units.ext ?_⟩
  obtain ⟨c, hc'⟩ := hc w hw
  have pw : ∀ i : ℕ, (val u (t (w ^ i)) y J).val = gs p y ⊤ c ^ i * (val u (𝟙 Y) y J).val := by
    intro i
    induction i with
    | zero => rw [pow_zero, pow_zero, t₁, _root_.one_mul]
    | succ i ih => rw [pow_succ w, ← tm, hc' _ _ y J hJ, tp, ih]; ring
  have h1 := pw n
  rw [hw, t₁] at h1
  have h2 : gs p y ⊤ c ^ n = 1 := (Units.mul_left_inj _).1 (h1.symm.trans (_root_.one_mul _).symm)
  rw [hv w c hc' y J hJ, h2, _root_.one_mul]
end GlobalTheory.GoodPoint
