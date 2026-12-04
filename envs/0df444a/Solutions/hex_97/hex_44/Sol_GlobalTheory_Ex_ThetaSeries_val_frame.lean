-- Prove2me | solution 1 for GlobalTheory.Ex.ThetaSeries.val_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T22:53:53.965581+00:00
-- url     : https://prove2.me/submissions/98452290-b5aa-4533-8efe-cb8949a853eb

import Mathlib
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_de.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ThetaConstantEqSumThetaTermsOddMultiple
import Definitions.hex_48.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueThetaConst
import Definitions.hex_36.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UnivIdentity
import Definitions.hex_38.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsThetaPtOverOfSubsingleton
import Definitions.hex_0a.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NormalisingFactorStatement
import Definitions.hex_8b.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaConstantsEqDegenerationSeries
import Theorems.hex_f1.hex_c7.Thm_GlobalTheory_Ex_ThetaSeries_cubN_map
import Theorems.hex_f3.hex_11.Thm_GlobalTheory_Ex_ThetaSeries_dbl_map
import Theorems.hex_d9.hex_11.Thm_GlobalTheory_Ex_ThetaSeries_mulq_map
import Theorems.hex_2f.hex_3c.Thm_GlobalTheory_Ex_ThetaSeries_val_nu
import Theorems.hex_0c.hex_7b.Thm_GlobalTheory_Ex_ThetaSeries_val_kap
import Theorems.hex_27.hex_20.Thm_GlobalTheory_Ex_ThetaSeries_sU_val
import Theorems.hex_67.hex_8a.Thm_GlobalTheory_Ex_ThetaSeries_sU_inj
import Theorems.hex_ae.hex_ce.Thm_GlobalTheory_Ex_ThetaSeries_good
import Theorems.hex_86.hex_47.Thm_GlobalTheory_Ex_ThetaSeries_c_vF
import Theorems.hex_db.hex_86.Thm_GlobalTheory_Ex_ThetaSeries_c_rg
import Theorems.hex_48.hex_c8.Thm_GlobalTheory_Ex_ThetaSeries_cubV_eq
import Theorems.hex_98.hex_13.Thm_GlobalTheory_Ex_ThetaSeries_sym_eq
import Theorems.hex_be.hex_17.Thm_GlobalTheory_Ex_ThetaSeries_pt_val
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_f0.hex_89.Thm_GlobalTheory_AddLaw_Represents_ne_zero
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_17.hex_3f.Thm_GlobalTheory_FamFree_IsSecBasis_ne_zero
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_c9.hex_94.Thm_GlobalTheory_T_wQ_characterization_and_mul_relation
import Theorems.hex_59.hex_18.Thm_GlobalTheory_UT_PhiOrder_exists_kap
import Theorems.hex_d6.hex_8f.Thm_GlobalTheory_UT_SymFrame_exists_kap
import Theorems.hex_82.hex_30.Thm_GlobalTheory_UT_SymFrame_exists_nu
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
noncomputable section
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.ThetaSeries
open GlobalTheory.UT GlobalTheory.UT.SymFrame ReciprocityTheory.ChartRestriction.G.DVR
open CoefBasic
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {F : Type} [Field F] [Algebra (FractionRing R) F]
  {N : NumD F} (ν : NumOf D F N) (y : (TF (R := R) F).left)
namespace GlobalTheory.Ex.ThetaSeries
theorem _root_.solution [IsNoetherianRing R] (hL : Laws) {k : ℕ} (hk : Odd k) {p : QkPt D F k} {q : N.QT k} (hq : ν.QPt p q)
    {w} (hw : TXFrame k p w) : val w (𝟙 _) y ν.J = sU y (N.wQ q) := by
  have hJ := good ν y
  obtain ⟨n, hn⟩ := exists_nu (D := D) hL.mulPull k
  obtain ⟨κ, hκ⟩ := exists_kap (D := D) hL.mulPull k
  let u : Fˣ := Units.mk0 (vF (F := F) w (𝟙 _) ν.J) fun h =>
    Units.ne_zero _ ((c_vF ν y w _).symm.trans ((congrArg (cstH y) h).trans (map_zero _)))
  have hu : val w (𝟙 _) y ν.J = sU y u := Units.ext (c_vF ν y w _).symm
  have a₁ := hw.2.1 n hn y _ hJ
  have a₂ := hw.2.2 κ hκ y _ hJ
  have b₁ := val_nu hL.globalFns hn p.g.b hJ
  have b₂ := val_kap hL.globalFns hκ p.g.b hJ
  have hb : p.g.b = ν.eA.toMonoidHom q.1.2.b := hq.2.1.symm
  have c₁ : val (p.g.s p.y) (𝟙 _) y ν.J = sU y (q.1.2.s q.1.1.toAdd) := by
    rw [← hq.1]; exact pt_val ν y hq.2 _
  have c₂ : @id ((TF (R := R) F).left.presheaf.stalk y)ˣ (val (D.psi p.y) (jFK (R := R) F) y ν.J) *
      rigV D (TF (R := R) F).hom y ν.J = sU y (N.ψ q.1.1.toAdd) := by
    rw [← hq.1]
    refine Units.ext ?_
    rw [sU_val, ν.ψ_eq, map_mul]
    exact congrArg₂ (· * ·) (c_vF ν y _ _).symm (c_rg ν y).symm
  rw [b₁, hu, c₁] at a₁
  rw [c₂, hu, eq_inv_of_mul_eq_one_left b₂] at a₂
  rw [hb, cubN_map _ (sU y) (cubV_eq ν y), dbl_map _ (sU y) (cubV_eq ν y) (sym_eq ν y)] at a₁
  rw [hb, mulq_map _ (sU y) (cubV_eq ν y) (sym_eq ν y)] at a₂
  rw [hu, ((GlobalTheory.T.wQ_characterization_and_mul_relation F N k hk q q).1 u).2 ⟨sU_inj y ?_, sU_inj y ?_⟩]
  · rw [NumD.tk, map_mul, map_mul, map_pow, map_pow, a₁, _root_.mul_assoc, div_mul_cancel]
  · rw [map_mul, map_pow, ← a₂, inv_mul_cancel_right]
end GlobalTheory.Ex.ThetaSeries
