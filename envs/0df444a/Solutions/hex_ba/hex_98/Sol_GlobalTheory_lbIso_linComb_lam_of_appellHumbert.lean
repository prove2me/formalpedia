-- Prove2me | solution 1 for GlobalTheory.lbIso_linComb_lam_of_appellHumbert
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T07:18:34.602656+00:00
-- url     : https://prove2.me/submissions/1132a005-0d8a-4350-b4f4-c1a9e2962c29

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_dd.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_CubeTrivialisationOnUniformisingSpace
import Definitions.hex_96.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LbIsoOfSameFactor
import Definitions.hex_0c.hex_57.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LbIsoLinCombLamOfAppellHumbert
import Theorems.hex_03.hex_61.Thm_GlobalTheory_SharpBundle_IsFrameAlong_linComb
import Theorems.hex_e4.hex_24.Thm_GlobalTheory_SharpBundle_isFrameAlong_comp
import Theorems.hex_0e.hex_86.Thm_GlobalTheory_SharpBundle_ah_step
import Theorems.hex_af.hex_2e.Thm_GlobalTheory_SharpBundle_lam_step
import Theorems.hex_02.hex_89.Thm_GlobalTheory_SharpBundle_sum_symmetrise
import Theorems.hex_b1.hex_36.Thm_GlobalTheory_CubeValues_comp_psum
import Theorems.hex_00.hex_6e.Thm_GlobalTheory_CubeValues_ex_zero
import Theorems.hex_fd.hex_9c.Thm_GlobalTheory_CubeValues_le_preimage_wchart
import Theorems.hex_76.hex_87.Thm_GlobalTheory_TangentOrigin_ex_zero
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_e8.hex_1b.Thm_GlobalTheory_lbIso_of_same_factor
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_7e.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_linComb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
noncomputable section
open GlobalTheory
open SharpBundle
namespace GlobalTheory
theorem _root_.solution : Out.Laws → Out.Laws2 → (∀ (S : Scheme.{0}) (P : Out.PolAV S) (M : LB P.A.left), M.IsLB → ∃ t : LB.Gen (Theta P.A M), t.IsGen) → ThetaUnifAV → ∀ (W : Matrix (Fin 8) (Fin 8) ℤ) (P : Out.PolAV (Sp ℂ)) (u : HolUnif P.A P.L P.g) (Hm : Matrix (Fin P.g) (Fin P.g) ℂ) (χ : u.Λ → ℂ) (P₀ : Out.PolAV (Sp ℂ)) (u₀ : HolUnif P₀.A P₀.L P₀.g) (H₀ : Matrix (Fin P₀.g) (Fin P₀.g) ℂ) (χ₀ : u₀.Λ → ℂ) (pr : Fin 8 → (P.A ⟶ P₀.A)) (R : Fin 8 → ((Fin P.g → ℂ) →ₗ[ℂ] (Fin P₀.g → ℂ))), u.IsAH Hm χ → u₀.IsAH H₀ χ₀ → (∀ i z, u₀.ex (R i z) = u.ex z ≫ pr i) → (∀ z w, hermForm Hm z w = ∑ i, ∑ j, ((W + W.transpose) i j : ℂ) * hermForm H₀ (R i z) (R j w)) → (∀ l : u.Λ, χ l = Complex.exp (Real.pi * Complex.I * ∑ i, ∑ j, (W i j : ℂ) * ((hermForm H₀ (R i l) (R j l)).im : ℂ))) → LBIso P.L (LB.LinComb (abelian₂ P₀.A P₀.L) (K := Fin 8 × Fin 8) (fun uv => (lift (pr uv.1) (pr uv.2)).left) (fun uv => W uv.1 uv.2)) := by
  intro h1 h2 h3 h4 W P u Hm χ P₀ u₀ H₀ χ₀ pr R hu hu₀ hR hH hχ
  let r : Fin 8 × Fin 8 → Fin 2 → Fin 8 := fun uv => ![uv.1, uv.2]
  have hpt : ∀ (uv : Fin 8 × Fin 8) (I : Finset (Fin 2)) z,
      ((u.ex z).left ≫ (lift (pr uv.1) (pr uv.2)).left) ≫ (psum P₀.A (x2 P₀.A) I).left =
        (u₀.ex (∑ a ∈ I, R (r uv a) z)).left := fun uv I z => by
    rw [← Over.comp_left, ← Over.comp_left,
      CubeValues.comp_psum u₀ (u.ex z ≫ lift (pr uv.1) (pr uv.2)) (x2 P₀.A) fun a => R (r uv a) z]
    intro k
    fin_cases k <;> simp [x2, r, hR]
  have hin : ∀ uv : Fin 8 × Fin 8, IsFrameAlong (fun z => (u.ex z).left ≫ (lift (pr uv.1) (pr uv.2)).left)
      (abelian₂ P₀.A P₀.L) (fun (j : ULift.{0} (Finset (Fin 2)) → P₀.L.ι) z =>
        ∏ I : ULift.{0} (Finset (Fin 2)), u₀.fr (j I) (∑ a ∈ I.down, R (r uv a) z) ^ ((-1 : ℤ) ^ (2 - I.down.card))) :=
    fun uv => IsFrameAlong.linComb _ P₀.L (K := ULift.{0} (Finset (Fin 2))) _ _
      (fun I i z => u₀.fr i (∑ a ∈ I.down, R (r uv a) z)) fun I => by
        simp only [hpt]
        simpa only [LinearMap.sum_apply] using isFrameAlong_comp u₀ (∑ a ∈ I.down, R (r uv a))
  have hout := IsFrameAlong.linComb (fun z => (u.ex z).left) (abelian₂ P₀.A P₀.L) (K := Fin 8 × Fin 8)
    (fun uv => (lift (pr uv.1) (pr uv.2)).left) (fun uv => W uv.1 uv.2) _ hin
  have hΛ : ∀ i (l : u.Λ), R i l ∈ u₀.Λ := fun i l => by
    rw [← u₀.ker, hR, (u.ker _).2 l.2, ← CubeValues.ex_zero u, ← hR, map_zero, CubeValues.ex_zero]
  refine GlobalTheory.lbIso_of_same_factor h1 h2 h3 h4 P _ _ u (withFrame u _ hout) P.isLB
    (LB.isLB_linComb (LB.isLB_linComb P₀.isLB _ _) _ _) rfl fun l i j z hi hj => ?_
  have hj' := (CubeValues.le_preimage_wchart (u.ex z).left (abelian₂ P₀.A P₀.L) _ j).1 hj
  have hst := fun uv : Fin 8 × Fin 8 => lam_step hu₀ (j uv) (fun a => R (r uv a) z) (fun a => R (r uv a) (z + l))
    (fun a => ⟨R (r uv a) l, hΛ _ l⟩) (fun a => map_add _ _ _) fun I => by
      rw [← hpt]
      exact (CubeValues.le_preimage_wchart _ P₀.L _ (j uv)).1 (hj' uv) I
  change u.fr i z * ∏ uv : Fin 8 × Fin 8, _ = u.fr i (z + l) * ∏ uv : Fin 8 × Fin 8, _
  simp only [hst, mul_zpow, Finset.prod_mul_distrib, ← Complex.exp_int_mul, ← Complex.exp_sum]
  rw [ah_step hu l i z hi, hχ, ← Complex.exp_add, hH, hH, ← sum_symmetrise W fun a b => hermForm H₀ (R a z) (R b l),
    ← sum_symmetrise W fun a b => hermForm H₀ (R a l) (R b l), ← Fintype.sum_prod_type' fun a b =>
      (W a b : ℂ) * ((hermForm H₀ (R a l) (R b l)).im : ℂ), Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, mul_comm _ (u.fr i (z + l)), _root_.mul_assoc]
  congr 3
  refine Finset.sum_congr rfl fun uv _ => ?_
  simp only [r, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring
end GlobalTheory
