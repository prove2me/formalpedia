-- Prove2me | solution 2 for GlobalTheory.LamT.exists_good_cmPt_at_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-08T02:23:42.540789+00:00
-- url     : https://prove2.me/submissions/7051aa00-1a9f-4452-8fcb-d48665e0a7df

import Mathlib
import Definitions.hex_6f.hex_59.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IntegralOf
import Definitions.hex_64.hex_0b.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_ExistsPrincipalLattice
import Definitions.hex_25.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_BaseNorm
import Definitions.hex_19.hex_52.Def_Formalism_LocalToGlobal_ProjectiveLattices_L2DefiniteCuspForms
import Definitions.hex_c1.hex_95.Def_Formalism_LocalToGlobal_ProjectiveLattices_NonnegIffOfLiesTotal
import Definitions.hex_5b.hex_fc.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_NonemptyUnitAt
import Definitions.hex_56.hex_9a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_NonvanishingNearMaximum
import Definitions.hex_03.hex_22.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmExistsHolds
import Definitions.hex_50.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsCmPointLatticeDataOfAdaptedBasisStatement
import Definitions.hex_12.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_UniversalTripleFibreKeyDataNonemptyField
import Definitions.hex_0a.hex_94.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_SabMapCancelAndCompOver
import Definitions.hex_26.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsGoodCmPointOfIntegralCmObjectStatement
import Definitions.hex_ad.hex_25.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsGoodCmPointAtCmBasisFrame
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_4d.hex_38.Thm_GlobalTheory_CM_cmExists_holds
import Theorems.hex_b7.hex_64.Thm_GlobalTheory_LamT_nonempty_fibKey
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_36.hex_58.Thm_GlobalTheory_T_exists_cmPoint_lattice_data_of_adapted_basis
import Theorems.hex_9a.hex_68.Thm_GlobalTheory_T_exists_good_cm_point_of_integral_cm_object
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_d3.hex_b2.Thm_GlobalTheory_sabMap_cancel_and_comp_over
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_76.hex_d2.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pullCubComp
import Theorems.hex_6d.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sabComp
import Theorems.hex_80.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_nonempty_unfAt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.LamCM Formalism.L2.Pj
open scoped ComplexOrder
open GlobalTheory GlobalTheory.CM GlobalTheory.Frames GlobalTheory.LamT
open GlobalTheory GlobalTheory.LamT
namespace GlobalTheory.LamT
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) [StarRing (𝓞 E)], (∀ a : 𝓞 E, star a = H.bar a) → ∀ (r : ℕ) (U : Unf Xo c c.F.val.toRingHom r), IsUnf U → 0 < r → ∀ (k : U.Comp) (x₀ : (U.X k).dom) (Xx : FD.DataX E r) (hX : Xx.toData = U.X k) (𝔄 : FractionalIdeal (nonZeroDivisors (𝓞 E)) E), 𝔄 ≠ 0 → Xx.Λ = Submodule.span (𝓞 E) {v | ∃ a ∈ 𝔄, ∃ u ∈ Xx.L', v = a • u} → ∀ (La : ℝ) (lam : Fin r → Fin r → E), FD.LamBasis Xx La (hX ▸ x₀.1) lam → ∃ (z : CMPt Xo c) (σ₁ : z.K →ₐ[c.F] CAt c.F.val.toRingHom), z.Good (Module.finrank ℚ E / 2) La ∧ spMap σ₁.toRingHom ≫ z.y.x = (U.un k x₀).x := by
  intro E _ _ _ H Dw l Xo c _ hstar r U hU hr k x₀ Xx hX 𝔄 h𝔄 hΛ La lam hlam
  obtain ⟨W⟩ := PullbackSections.nonempty_unfAt hU k x₀
  obtain ⟨Z, hZ⟩ := GlobalTheory.T.exists_cmPoint_lattice_data_of_adapted_basis E H Dw l Xo c r U hU hr k x₀ W Xx hX 𝔄 h𝔄 hΛ La lam hlam
  have hfd : FiniteDimensional ℚ c.F := inferInstance
  obtain ⟨K₁, nf, hk, ρ, X, y, t₀, m, m', -, -, -, -, -, hle, hρ, hhh, hy, hpt, -⟩ :=
    GlobalTheory.CM.cmExists_holds E H Dw l Xo W.g _ W.F (W.ik k) W.Pm W.per Z c.F hfd
  letI : Algebra c.F K₁ := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  obtain ⟨Φ⟩ := GlobalTheory.LamT.nonempty_fibKey E H Dw l Xo K₁ y (by have := hU.1; omega)
  obtain ⟨n, -⟩ := (GlobalTheory.sabMap_cancel_and_comp_over E H _ _ _ Xo.univ.t t₀ Φ.T.t y y (𝟙 _) m Φ.m
    (Category.id_comp _).symm).1
  obtain ⟨mB⟩ : Nonempty (SABMap Φ.T.t X.B.t (spMap (algebraMap (𝓞 K₁) K₁))) := by
    obtain ⟨mm, -⟩ := sabComp pullCubComp E H _ _ _ X.B.t t₀ Φ.T.t _ _ m' n
    rw [Category.id_comp] at mm
    exact ⟨mm⟩
  let σ₁ : K₁ →ₐ[c.F] CAt c.F.val.toRingHom :=
    { (algebraMap K₁ ℂ : K₁ →+* ℂ) with commutes' := fun _ => rfl }
  obtain ⟨z, σ', hz, he⟩ := GlobalTheory.T.exists_good_cm_point_of_integral_cm_object E H Dw l Xo c hstar K₁ ρ (algebraMap K₁ ℂ) X La y Φ mB
    (fun τ => by
      show τ (H.rt : E) = H.rt0 ↔ _
      rw [← hρ, Subtype.ext_iff]
      exact Iff.rfl)
    (fun j τ => by rw [hhh]; exact hZ j τ) hy _ σ₁
  exact ⟨z, σ', hz, he.trans (hpt.trans W.pt.symm)⟩
end GlobalTheory.LamT
