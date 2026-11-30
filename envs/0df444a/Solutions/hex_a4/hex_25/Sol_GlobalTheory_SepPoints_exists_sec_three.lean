-- Prove2me | solution 1 for GlobalTheory.SepPoints.exists_sec_three
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:46:32.023198+00:00
-- url     : https://prove2.me/submissions/9b7019b4-1cc5-4720-9930-4b89c42d980b

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_09.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_SectionArithmetic
import Definitions.hex_46.hex_90.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsIsoOfIsClosedImmersionOfThickenings
import Definitions.hex_87.hex_14.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueSecEqMulGen
import Definitions.hex_56.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsGenOfMemChart
import Definitions.hex_8f.hex_43.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsGenOfAssociated
import Theorems.hex_6b.hex_89.Thm_GlobalTheory_SepPoints_exists_gen_three
import Theorems.hex_e8.hex_aa.Thm_GlobalTheory_SepPoints_exists_sec_at
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_f5.hex_a7.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_sec
import Theorems.hex_22.hex_e9.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sval_genSec
import Theorems.hex_13.hex_87.Thm_ReciprocityTheory_ChartRestriction_G_H1_SectionArithmetic_sval_mulSec
import Theorems.hex_1a.hex_15.Thm_ReciprocityTheory_ChartRestriction_G_H1_SectionArithmetic_sval_powSec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.H1.SectionArithmetic TopologicalSpace
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.SepPoints
variable {S : Scheme.{0}} {G : Over S} [GrpObj G] [IsCommMonObj G] {L : LB G.left}
variable {B : Over S} (θ : LB.Sec (LB.LinComb L (fun _ : Fin 1 => (snd B G).left) (fun _ => 1)))
namespace GlobalTheory.SepPoints
theorem _root_.solution (hL : L.IsLB) (t : LB.Gen (Theta G L)) (ht : t.IsGen) {T : Over S}
    (v : T ⟶ B) (a b c : T ⟶ G) (m : ℕ) (hc : a * b ^ m * c = 1) (i : Fin 4 → L.ι)
    (hi : ∀ k (y : T.left),
      (![a.left, b.left, c.left, (1 : T ⟶ G).left] k) y ∈ L.U (i k)) :
    ∃ s : LB.Sec (LB.LinComb L (fun _ : Fin 1 => (snd T G).left) (fun _ => ((m + 2 : ℕ) : ℤ))),
      ∀ (w : T ⟶ G) (z : T.left) (J), Good L z J →
        Associated (sval s (ptSecT G w).left z J)
          (sval θ (lift v (a * w)).left z J * sval θ (lift v (b * w)).left z J ^ m *
            sval θ (lift v (c * w)).left z J) := by
  obtain ⟨u, hu⟩ := exists_gen_three hL t ht (fst T G ≫ a) (fst T G ≫ b) (fst T G ≫ c) (snd T G) m
    (by rw [← MonObj.comp_pow, ← MonObj.comp_mul, ← MonObj.comp_mul, hc, MonObj.comp_one]) i (by
    intro k y
    have := hi k ((fst T G).left y)
    fin_cases k
    · exact this
    · exact this
    · exact this
    · rw [← MonObj.comp_one (fst T G)]; exact this)
  obtain ⟨sa, ha⟩ := exists_sec_at θ hL (fst T G ≫ v) ((fst T G ≫ a) * snd T G)
  obtain ⟨sb, hb⟩ := exists_sec_at θ hL (fst T G ≫ v) ((fst T G ≫ b) * snd T G)
  obtain ⟨sc, hc'⟩ := exists_sec_at θ hL (fst T G ≫ v) ((fst T G ≫ c) * snd T G)
  obtain ⟨s, hs⟩ := exists_sec hL (φ' := fun _ : Fin 1 => (snd T G).left)
    (ε' := fun _ => ((m + 2 : ℕ) : ℤ)) (fun U _ h => by
      refine ((Fintype.prod_sum_type _).trans (congrArg₂ (· * ·) ((Fintype.prod_sum_type _).trans
        (congrArg₂ (· * ·) (Fintype.prod_sum_type _) rfl)) rfl)).trans ?_
      apply Additive.ofMul.injective
      simp [Fin.prod_univ_succ, ofMul_mul, ofMul_inv, ofMul_zpow, ofMul_pow]
      module)
    (mulSec (mulSec (mulSec sa (powSec fun _ : Fin m => sb)) sc) (genSec u hu))
  refine ⟨s, fun w z J hJ => ?_⟩
  have e : ∀ d : T ⟶ G, lift (ptSecT G w ≫ fst T G ≫ v) (ptSecT G w ≫ ((fst T G ≫ d) * snd T G)) =
      lift v (d * w) := fun d => by
    rw [MonObj.comp_mul, ptSecT, lift_fst_assoc, lift_fst_assoc, lift_snd, Category.id_comp,
      Category.id_comp]
  rw [hs _ _ z J hJ, sval_mulSec _ _ _ _ hJ, sval_mulSec _ _ _ _ hJ, sval_mulSec _ _ _ _ hJ,
    sval_powSec _ _ _ hJ, sval_genSec _ _ _ _ hJ, ha _ _ z J hJ, hb _ _ z J hJ, hc' _ _ z J hJ, e, e, e,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact associated_mul_unit_left _ _ (Units.isUnit _)
end GlobalTheory.SepPoints
