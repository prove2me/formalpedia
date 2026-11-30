-- Prove2me | solution 1 for GlobalTheory.TorsionTranslate.exists_square
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T09:03:30.529161+00:00
-- url     : https://prove2.me/submissions/78c25103-8c1a-4267-9158-0faf0231af34

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_4d.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifPowOf3
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_a6.hex_68.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigIsoCongr
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_dd.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsRatioPoints
import Definitions.hex_ae.hex_82.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ComparisonTorusInvariant
import Definitions.hex_e3.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpandsAtTranslateTorsion
import Theorems.hex_7b.hex_93.Thm_GlobalTheory_TorsionTranslate_comp_pt
import Theorems.hex_e6.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_DVR_mulGen_isGen
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_0f.hex_cd.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_cubN
import Theorems.hex_ef.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_gen
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory
open GlobalTheory.TorsionTranslate
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R}
variable {D : DegData R I} {A : PolAV (Spec (CommRingCat.of (FractionRing R)))}
  {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G] (U : UnifPre I D A G)
variable {S : Scheme.{0}} {H : Over S} [GrpObj H] [IsCommMonObj H] {L : RigLB H} (c : CubicalStr H L)
namespace GlobalTheory.TorsionTranslate
theorem _root_.solution (k : ℕ) (x : 𝟙_ (Over S) ⟶ H) (hx : x ^ k = 1)
    (ν : LB.Gen (LB.LinComb L.L (K := Fin 2) ![eSec H, x.left] (DegPre.lineε k))) (hν : ν.IsGen) :
    ∃ u : LB.Gen (LB.LinComb L.L (K := Fin 2) ![𝟙 H.left, (𝟙 H * (toUnit H ≫ x)).left] ![(k : ℤ), -(k : ℤ)]),
      u.IsGen ∧ ∀ (T : Over S) (ρ : T ⟶ H) (z : T.left) (J), Good L.L z J →
        val u ρ.left z J = cubN (cubV c z J) k 1 (toUnit T ≫ x) ρ * val ν (toUnit T).left z J := by
  have hm : (toUnit H ≫ x) ^ k = 1 :=
    (map_pow (preHom (toUnit H)) x k).symm.trans ((congrArg _ hx).trans (map_one (preHom (toUnit H))))
  obtain ⟨N, hN, vN⟩ := exists_cubN c 1 (toUnit H ≫ x) (𝟙 H) k
  obtain ⟨u, hu, vu⟩ := exists_gen L.isLB (φ' := ![𝟙 H.left, (𝟙 H * (toUnit H ≫ x)).left])
    (ε' := ![(k : ℤ), -(k : ℤ)]) (fun V _ h => by
      refine (Fintype.prod_sum_type _).trans ?_
      have e₁ : (toUnit H).left ≫ eSec H = (1 : H ⟶ H).left := rfl
      have e₂ : (toUnit H).left ≫ x.left = (toUnit H ≫ x).left := rfl
      rw [Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_eight, mul_comm (𝟙 H)]
      simp only [Sum.elim_inl, Sum.elim_inr, Matrix.cons_val, hm, _root_.mul_one, _root_.one_mul, e₁, e₂, Over.id_left,
        DegPre.lineε]
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_zpow]
      module)
    (LB.mulGen L.L _ _ _ _ N (LB.pullGen L.L _ _ ν (toUnit H).left))
    (DVR.mulGen_isGen _ _ _ _ _ _ _ hN (DVR.pullGen_isGen _ _ _ _ hν _))
  refine ⟨u, hu, fun T ρ z J hJ => (vu _ _ z J hJ).trans ((val_mul hJ _ _ _).trans (congrArg₂ (· * ·)
    ((vN T ρ z J hJ).trans ?_) ((val_pull hJ _ _ _).trans ?_)))⟩
  · rw [MonObj.comp_one, comp_pt, Category.comp_id]
  · rw [← Over.comp_left, comp_toUnit]
end GlobalTheory.TorsionTranslate
