-- Prove2me | solution 1 for GlobalTheory.ThetaDet.exists_embedding
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T07:23:26.033015+00:00
-- url     : https://prove2.me/submissions/ad929c69-43da-4b2d-9a1d-d6a2a96201ba

import Mathlib
import Definitions.hex_71.hex_89.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_EndDeterminedOnTorsion
import Definitions.hex_88.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_VanishingIdealConePrimeHomogeneous
import Definitions.hex_53.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsHomogenisation
import Definitions.hex_17.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HilbEqFinrankQuotPiece
import Definitions.hex_87.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_EqOfValHomEq
import Definitions.hex_12.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsIntegralOfIsAbelianSchemeField
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_23.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PullChartIsLB
import Definitions.hex_23.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsVVGenOfIsThetaFamily
import Definitions.hex_4d.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsIndepSections
import Definitions.hex_d3.hex_80.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_DegreeFormsDimensionAbelianConeLe
import Definitions.hex_77.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_MemVanishingIdealOfFormVanishingTorsionStatement
import Definitions.hex_9c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_ExistsIsoOfEqualCoordinateConesStatement
import Definitions.hex_0c.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsClosedImmersionOfSpanLinePowerSectionsStatement
import Definitions.hex_fd.hex_65.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_HomogeneousCoordsOfIsValueAtFrameStatement
import Definitions.hex_00.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_ThetaFamilyOriginGermOfMultiplicationStatement
import Definitions.hex_c0.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_LbIsoPullOfHomPreservingCoordinatesStatement
import Definitions.hex_8f.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_ThetaPtSupportMeetsEveryCosetStatement
import Definitions.hex_70.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_LevelBasisEqOfSameThetaPtStatement
import Definitions.hex_f2.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_ExistsLevelThetaPtOfPolarisedIsoStatement
import Definitions.hex_20.hex_db.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_ThetaPointDeterminesPolarisedLevel
import Theorems.hex_7a.hex_f4.Thm_GlobalTheory_ThetaDet_levelPoint_zero
import Theorems.hex_ab.hex_90.Thm_GlobalTheory_T_homogeneousCoords_of_isValueAt_frame
import Theorems.hex_b1.hex_8a.Thm_GlobalTheory_T_isClosedImmersion_of_span_linePowerSections
import Theorems.hex_1f.hex_f0.Thm_GlobalTheory_T_thetaFamily_origin_germ_of_multiplication
import Theorems.hex_1d.hex_62.Thm_GlobalTheory_ZH_CrdCalc_crd_smul
import Theorems.hex_67.hex_8c.Thm_GlobalTheory_ZH_RatModel_val_mul
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_2a.hex_ca.Thm_GlobalTheory_theta_coordinates
import Theorems.hex_9b.hex_e4.Thm_ReciprocityTheory_ChartRestriction_G_DVR_exists_gen_of_local
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow



set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ZH
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.ThetaDet
namespace GlobalTheory.ThetaDet
theorem _root_.solution (h : Out.Laws) {g m r N N' : ℕ} (hN : N = m ^ 2) (hN' : N' = r * m) (h4 : 4 ≤ N) {K : Type}
    [Field K] [IsAlgClosed K] (hK : (N' : K) ≠ 0) [NeZero (N' ^ 2)] (P : Out.PolAV (Sp K)) (hg : P.g = g)
    {ze : Γ((Out.baseOver (Sp K)).left, ⊤)ˣ} (lev : Out.Level P (N' ^ 2) ze)
    {v : (Fin (2 * g) → ZMod (N' ^ 2)) → Γ((Out.baseOver (Sp K)).left, ⊤)}
    (hv : Out.IsThetaPt P N' (levelPoint lev hg) v) :
    ∃ (s : (Fin (2 * g) → ZMod (N' ^ 2)) → (lbPow P.L N).Sec) (θ : (lbPow P.L 1).Sec),
      ImmBy P.A.hom _ s Set.univ ∧
      (∀ c, Crd (lbPow P.L N) s ((levelPoint lev hg c ^ N').left : Sp K ⟶ P.A.left)
        fun a => (Scheme.ΓSpecIso (CommRingCat.of K)).hom.hom
          ((ze ^ thetaCoordExp m r a c).val * v (thetaCoordIdx m r a c))) ∧
      (∃ l, θ.f l ≠ 0) ∧ ∀ (y : P.A.left) k l, y ∈ (lbPow P.L N).U k → (Out.mulA P.A m).left y ∈ (lbPow P.L 1).U l →
        Associated (gs (𝟙 P.A.left) y ((lbPow P.L N).U k) ((s 0).f k))
          (gs (Out.mulA P.A m).left y ((lbPow P.L 1).U l) (θ.f l)) := by
  have hodd : Odd N' := hv.1
  obtain ⟨⟨th, t, hth, htf⟩, hform⟩ := (theta_coordinates h g m r N N' hN hN').1 (Sp K) P hg ze lev v hv
  obtain ⟨hcoord, -⟩ := hform th t hth htf
  obtain ⟨-, -, hrest⟩ := (theta_coordinates h g m r N N' hN hN').2 K hodd hK P hg ze lev
  obtain ⟨hspan, -, -⟩ := hrest th t hth htf
  obtain ⟨ρ, e⟩ : ∃ ρ : P.A.left ⟶ (Out.baseOver (Sp K) ⊗ P.A).left,
      ρ ≫ (snd (Out.baseOver (Sp K)) P.A).left = 𝟙 P.A.left :=
    ⟨(lift (Over.homMk P.A.hom (by simp [Out.baseOver])) (𝟙 P.A)).left, by rw [← Over.comp_left, lift_snd]; rfl⟩
  obtain ⟨hθ, hassoc⟩ := T.thetaFamily_origin_germ_of_multiplication h K P N m _ (fun a => levelPoint lev hg a ^ r ^ 2) th t ρ e 0 hth htf
    (by rw [levelPoint_zero, one_pow])
  refine ⟨fun a => PowSec.down P.L (snd (Out.baseOver (Sp K)) P.A).left ρ e (N : ℤ) (t a),
    PowSec.down P.L (snd (Out.baseOver (Sp K)) P.A).left ρ e ((1 : ℕ) : ℤ) th,
    T.isClosedImmersion_of_span_linePowerSections h K P N _ t ρ e h4 hspan, ?_, hθ, hassoc⟩
  intro c
  obtain ⟨u, hu⟩ := hcoord c _ (DVR.exists_gen_of_local (V := K) P.L P.isLB _ _).choose_spec
  have hc := T.homogeneousCoords_of_isValueAt_frame K P N _ t ρ e (levelPoint lev hg c ^ N') _ _ hu
  set φ := CommRingCat.Hom.hom (Scheme.ΓSpecIso (CommRingCat.of K)).hom with hφ
  have hu1 : φ ((u⁻¹ : Γ((Out.baseOver (Sp K)).left, ⊤)ˣ) : Γ((Out.baseOver (Sp K)).left, ⊤)) * φ (u : Γ((Out.baseOver (Sp K)).left, ⊤)) = 1 := by
    rw [← map_mul, Units.inv_mul, map_one]
  convert ZH.CrdCalc.crd_smul (Units.map φ.toMonoidHom u⁻¹) hc using 1
  funext a
  simp only [Units.coe_map, MonoidHom.coe_coe, RingHom.toMonoidHom_eq_coe, Units.val_mul, map_mul]
  linear_combination (-(φ ((ze ^ thetaCoordExp m r a c : Γ((Out.baseOver (Sp K)).left, ⊤)ˣ) : Γ((Out.baseOver (Sp K)).left, ⊤)) * φ (v (thetaCoordIdx m r a c)))) * hu1
end GlobalTheory.ThetaDet
