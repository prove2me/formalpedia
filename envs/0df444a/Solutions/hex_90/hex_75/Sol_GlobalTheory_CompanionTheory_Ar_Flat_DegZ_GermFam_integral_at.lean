-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.DegZ.GermFam.integral_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:47:33.84989+00:00
-- url     : https://prove2.me/submissions/f5210b75-0463-4f7a-9cb1-af6dbef4be44

import Mathlib
import Definitions.hex_38.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsSubMemEigW
import Definitions.hex_ea.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IntersectionHiddenFirstStatement
import Definitions.hex_98.hex_70.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FibreCurveDegreeCompareStatement
import Definitions.hex_a6.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FibrePowerFreeConjInjectiveStatement
import Definitions.hex_f9.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FormalGermBaseChangeStatement
import Definitions.hex_d1.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FormalIsomorphismTransportStatement
import Definitions.hex_90.hex_34.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FibreCurveGermPowers
import Theorems.hex_9a.hex_d0.Thm_GlobalTheory_CompanionTheory_Ar_Flat_DegZ_GermFam_trans_integral
import Theorems.hex_21.hex_c2.Thm_GlobalTheory_CompanionTheory_Ar_Flat_DegZ_GermFam_entries_mem
import Theorems.hex_98.hex_a0.Thm_GlobalTheory_CompanionTheory_Ar_Flat_DegZ_GermFam_val_le_one
import Theorems.hex_14.hex_68.Thm_Formalism_FrobeniusOrbits_Cond_z_spec
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_3d.hex_68.Thm_GlobalTheory_CompanionTheory_Ar_Conj_IsMapOf_trans
import Theorems.hex_27.hex_2e.Thm_GlobalTheory_CompanionTheory_Ar_Flat_DegZ_bil_map
import Theorems.hex_72.hex_11.Thm_GlobalTheory_CompanionTheory_Ar_Flat_DegZ_lin_map
import Theorems.hex_4d.hex_2c.Thm_GlobalTheory_CompanionTheory_Ar_HT_LatBasic_val_le_one
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_5e.hex_57.Thm_GlobalTheory_T_formal_isomorphism_transport
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.CompanionTheory.Ar.Flat.DegZ
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.DegZ GlobalTheory.CompanionTheory.Ar.Flat.DegZ.GermFam
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} [StarRing (𝓞 E)] {X : Scheme.{0}}
  {t : SAB H X} {Ω : Type} [Field Ω] {ξ : Sp Ω ⟶ X} {d : ℕ} {M : LieModel t.G ξ (Fin d → Ω)}
namespace GlobalTheory.CompanionTheory.Ar.Flat.DegZ.GermFam
theorem _root_.solution (S : GermSys t ξ M) {ϖ : Ω} (Γ : FibreCurve ξ ϖ) (hξ : IsCptGen ξ) (i : Γ.C.I)
    {B' : Germ.FB (X.presheaf.stalk (centre Γ.η)) d (𝓞 E)} {φ' ψ' : Germ.Pt (X.presheaf.stalk (centre Γ.η)) 1 d}
    {lam' : Germ.PS (X.presheaf.stalk (centre Γ.η)) 2 d}
    (hiso : IsIso (S.g ⟨centre Γ.η, Γ.η_spec⟩).B B' φ' ψ' lam')
    (he : transH (S.φ ⟨centre (Γ.z i), Γ.z_spec i⟩) (S.ψ ⟨centre (Γ.z i), Γ.z_spec i⟩)
        (S.lam ⟨centre (Γ.z i), Γ.z_spec i⟩) =
      transH (S.φ ⟨centre Γ.η, Γ.η_spec⟩) (S.ψ ⟨centre Γ.η, Γ.η_spec⟩) (S.lam ⟨centre Γ.η, Γ.η_spec⟩) ∘ₗ
        transH (fun l => MvPowerSeries.map (genMap ξ ⟨centre Γ.η, Γ.η_spec⟩) (φ' l))
          (fun l => MvPowerSeries.map (genMap ξ ⟨centre Γ.η, Γ.η_spec⟩) (ψ' l))
          (MvPowerSeries.map (genMap ξ ⟨centre Γ.η, Γ.η_spec⟩) lam'))
    (hl : stdLat (regAt ξ ⟨centre (Γ.z i), Γ.z_spec i⟩)
        (transH (S.φ ⟨centre Γ.η, Γ.η_spec⟩) (S.ψ ⟨centre Γ.η, Γ.η_spec⟩) (S.lam ⟨centre Γ.η, Γ.η_spec⟩)) =
      stdLat (regAt ξ ⟨centre (Γ.z i), Γ.z_spec i⟩)
        (transH (S.φ ⟨centre (Γ.z i), Γ.z_spec i⟩) (S.ψ ⟨centre (Γ.z i), Γ.z_spec i⟩)
          (S.lam ⟨centre (Γ.z i), Γ.z_spec i⟩)))
    (a b : Fin d) :
    Γ.C.v i (lin (fun l => MvPowerSeries.map (Scheme.stalkClosedPointTo Γ.η).hom (φ' l)) 1 a b) ≤ 1 ∧
      Γ.C.v i (lin (fun l => MvPowerSeries.map (Scheme.stalkClosedPointTo Γ.η).hom (ψ' l)) 1 a b) ≤ 1 ∧
      Γ.C.v i (bil (MvPowerSeries.map (Scheme.stalkClosedPointTo Γ.η).hom lam') 1 1 a b) ≤ 1 := by
  have h0 := (GlobalTheory.T.formal_isomorphism_transport Ω d (𝓞 E) S.g₀.B (S.BK ⟨centre Γ.η, Γ.η_spec⟩) _ _ _
    (S.iso ⟨centre Γ.η, Γ.η_spec⟩)).2.2.1.1
  have h1 := (GlobalTheory.T.formal_isomorphism_transport _ d (𝓞 E) _ _ _ _ _ hiso).2.1
  have h2 : lin (fun l => MvPowerSeries.map (genMap ξ ⟨centre Γ.η, Γ.η_spec⟩) (ψ' l)) 1 *
      lin (fun l => MvPowerSeries.map (genMap ξ ⟨centre Γ.η, Γ.η_spec⟩) (φ' l)) 1 = 1 := by
    rw [lin_map, lin_map, ← Matrix.map_mul]
    exact (congrArg (fun m => Matrix.map m (genMap ξ ⟨centre Γ.η, Γ.η_spec⟩)) h1).trans
      (Matrix.map_one _ (map_zero _) (map_one _))
  obtain ⟨e1, e2, e3⟩ := entries_mem (A := regAt ξ ⟨centre (Γ.z i), Γ.z_spec i⟩) _ _ _ h2
    (fun y hy => trans_integral he h0 hl y hy) a b
  rw [lin_map, Matrix.map_apply] at e1 e2
  rw [bil_map, Matrix.map_apply] at e3
  refine ⟨?_, ?_, ?_⟩
  · have e : (lin (fun l => MvPowerSeries.map (Scheme.stalkClosedPointTo Γ.η).hom (φ' l)) 1 a b : Γ.κ) =
        (Scheme.stalkClosedPointTo Γ.η).hom (lin φ' 1 a b) :=
      congrFun (congrFun (lin_map (Scheme.stalkClosedPointTo Γ.η).hom φ' 1) a) b
    rw [e]
    exact val_le_one hξ Γ i _ e1
  · have e : (lin (fun l => MvPowerSeries.map (Scheme.stalkClosedPointTo Γ.η).hom (ψ' l)) 1 a b : Γ.κ) =
        (Scheme.stalkClosedPointTo Γ.η).hom (lin ψ' 1 a b) :=
      congrFun (congrFun (lin_map (Scheme.stalkClosedPointTo Γ.η).hom ψ' 1) a) b
    rw [e]
    exact val_le_one hξ Γ i _ e2
  · have e : (bil (MvPowerSeries.map (Scheme.stalkClosedPointTo Γ.η).hom lam') 1 1 a b : Γ.κ) =
        (Scheme.stalkClosedPointTo Γ.η).hom (bil lam' 1 1 a b) :=
      congrFun (congrFun (bil_map (Scheme.stalkClosedPointTo Γ.η).hom lam' 1 1) a) b
    rw [e]
    exact val_le_one hξ Γ i _ e3
end GlobalTheory.CompanionTheory.Ar.Flat.DegZ.GermFam
