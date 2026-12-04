-- Prove2me | solution 1 for GlobalTheory.HkIntegral.PullScalar.tie_pt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T18:30:05.732003+00:00
-- url     : https://prove2.me/submissions/c29c9d24-c825-47e5-9b69-7798498b466b

import Mathlib
import Definitions.hex_43.hex_40.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsTranslSum
import Definitions.hex_66.hex_69.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ValVEqOneIntegralGenerators
import Definitions.hex_50.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_SabMapOfIsoOfExtendGen
import Definitions.hex_c2.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingStalkGeneric
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsIntegralOfSmoothFieldOfConnectedSpace
import Definitions.hex_f2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FormallyUnramifiedOfTangentMapInjective
import Definitions.hex_fc.hex_3d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_NuExtA
import Definitions.hex_29.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralScalarOfPulledBackGeneratorExtendsModel
import Theorems.hex_27.hex_a2.Thm_GlobalTheory_HkIntegral_PullScalar_sv_zCast
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_13.hex_5a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_good
import Theorems.hex_7c.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sval_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.ThetaTrace GlobalTheory.HeckeFrCompare GlobalTheory.PlaceInt
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.HkIntegral
open GlobalTheory GlobalTheory.HkIntegral GlobalTheory.HkIntegral.PullScalar
open TopologicalSpace IsLocalRing
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l} {c : Coeff l} {T : CDVR} {io : c.F →+* T.Fr} {y : IntFr Xo c T io}
namespace GlobalTheory.HkIntegral.PullScalar
theorem _root_.solution (I : IntData Xo c T io y.1) {g : I.t'.G.left ⟶ Gx (xOf y)}
    (g₁ : g ≫ (snd (Over.mk (xOf y)) Xo.univ.t.G).left = I.m1.φ)
    (g₂ : g ≫ (fst (Over.mk (xOf y)) Xo.univ.t.G).left = I.t'.G.hom) {M : ℕ}
    {t : LB.Sec (LPow Xo.univ.t.G Xo.univ.t.PP.L ((M : ℤ) ^ 2) (Over.mk (xOf y)))} {σ}
    (h : PullbackSections.SecTie I (M ^ 2) (PullbackSections.zCast Xo.univ.t.G (PullbackSections.natCast_sq M) t) σ)
    {Z : Scheme.{0}} (r : Z ⟶ I.t'.G.left) (z : Z) {J} (hJ : Good Xo.univ.t.PP.L z J)
    (ν : I.G.PP.L.ι) (κ : I.t'.PP.L.ι) (hν : I.m2.φ (r z) ∈ I.G.PP.L.U ν) (hκ : r z ∈ I.t'.PP.L.U κ) :
    ∃ τ, sv Xo.univ.t.G Xo.univ.t.PP t (r ≫ g) z J = (gw I.w1 r z (J (r ≫ I.m1.φ)) κ ^ (M : ℤ) ^ 2).val * τ ∧
      gs (r ≫ I.m2.φ) z (LB.wchart I.G.PP.L (fun _ : Fin 1 => 𝟙 I.G.G.left) fun _ => ν) (σ.f fun _ => ν) =
        (gw I.w2 r z ν κ ^ (M : ℤ) ^ 2).val * τ := by
  obtain ⟨σt, t₁, t₂⟩ := h
  obtain ⟨JG, hG, eG⟩ := exists_good _ I.G.PP.isLB z (K := PUnit) (fun _ => r ≫ I.m2.φ) (fun _ => ν)
    (fun _ _ _ => rfl) (fun _ => hν)
  obtain ⟨JA, hA, eA⟩ := exists_good _ I.t'.PP.isLB z (K := PUnit) (fun _ => r ≫ 𝟙 _) (fun _ => κ)
    (fun _ _ _ => rfl) (fun _ => hκ)
  have a₁ := t₁ Z r (r ≫ g) (by rw [Category.assoc]; exact congrArg (r ≫ ·) g₁)
    (by rw [Category.assoc]; exact congrArg (r ≫ ·) g₂) z J JA hJ hA
  have a₂ := t₂ Z r z JG JA hG hA
  rw [eA PUnit.unit] at a₁ a₂
  rw [eG PUnit.unit, sval_of σ _ z JG (fun _ => ν) (fun _ => by rw [Category.comp_id]; exact eG PUnit.unit)] at a₂
  refine ⟨sval σt r z JA, (sv_zCast _ _ (PullbackSections.natCast_sq M) t _ z J).symm.trans (a₁.trans ?_), a₂.trans ?_⟩ <;>
  · rw [← Nat.cast_pow, zpow_natCast, Units.val_pow_eq_pow_val]
    rfl
end GlobalTheory.HkIntegral.PullScalar
