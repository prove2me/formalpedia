-- Prove2me | solution 1 for GlobalTheory.ArcPull.psi_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T09:41:15.234129+00:00
-- url     : https://prove2.me/submissions/26c8fb70-900f-4fad-b316-640c05e5253c

import Mathlib
import Definitions.hex_63.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RelationsAreFunctions
import Definitions.hex_42.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_NonemptyCubicalPull
import Definitions.hex_65.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ValEqOfAppInjective
import Definitions.hex_06.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TauBimultOfIsPullDeg
import Definitions.hex_3f.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TraceFormTwistIsoOfPullback
import Theorems.hex_c1.hex_b4.Thm_GlobalTheory_PsiEvenPull_psi_pull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArcPull
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.PsiEvenPull (proj)
open scoped CategoryTheory.Obj
variable {R R' : Type} [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R'] {φ : R →+* R'} {D : DegPre R}
  {D' : DegPre R'} (hD : IsPullDeg φ D D') {Z : Scheme.{0}} (r : Z ⟶ (TK R).left) (r' : Z ⟶ (TK R').left)
  (hr : r' ≫ jK R' ≫ spMap φ = r ≫ jK R) {z : Z} {J : (Z ⟶ D.P.A.left) → D.P.L.ι} {J' : (Z ⟶ D'.P.A.left) → D'.P.L.ι}
  (hJ : Good D.P.L z J) (hJ' : Good D'.P.L z J')
include hr hJ hJ'
namespace GlobalTheory.ArcPull
theorem _root_.solution (x : D'.X) :
    val (D.psi (hD.xe x)) r z J = (om hD.w z J J' (r' ≫ D'.xK x))⁻¹ * val (D'.psi x) r' z J' := by
  have hW : r ≫ jK R = (r' ≫ hD.g) ≫ hD.W.ι := by
    rw [Category.assoc, hD.g_comm]; exact hr.symm
  obtain ⟨lam, l₁, l₂⟩ : ∃ lam : Z ⟶ (jK R ⁻¹ᵁ hD.W).toScheme, lam ≫ (jK R ⁻¹ᵁ hD.W).ι = r ∧
      lam ≫ (jK R ∣_ hD.W) = r' ≫ hD.g :=
    ⟨(isPullback_morphismRestrict (jK R) hD.W).lift _ _ hW.symm,
      (isPullback_morphismRestrict (jK R) hD.W).lift_snd _ _ _,
      (isPullback_morphismRestrict (jK R) hD.W).lift_fst _ _ _⟩
  have e := (val_pull hJ _ _ _).symm.trans ((val_corr hJ (hD.psiW.psi_eq (hD.xe x)) lam).trans (val_pull hJ _ _ _))
  rw [l₁, l₂] at e
  exact e.symm.trans (PsiEvenPull.psi_pull hD x r' z hJ hJ')
end GlobalTheory.ArcPull
