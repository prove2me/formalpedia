-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Conj.HcptTie.natCast_residue_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T10:41:30.451133+00:00
-- url     : https://prove2.me/submissions/2d58cbe8-f5e2-4f22-9a9d-282911257643

import Mathlib
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_ed.hex_d5.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CurveSemiAbelianConjecture
import Definitions.hex_81.hex_15.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_SeparableFormGroupElementFixesUniquePositiveLine
import Definitions.hex_d7.hex_62.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Proportional
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_1a.hex_14.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FibrePowerFreePullbackStatement
import Definitions.hex_6c.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PowFnsOfAbelianGenericStatement
import Definitions.hex_db.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtNoetherianModelNoetherianStatement
import Definitions.hex_89.hex_af.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeTensorPowerLineBundleStatement
import Definitions.hex_b8.hex_26.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EtaleSpaceCohomologyEqZeroOfSimplicialRowExact
import Definitions.hex_8d.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptInteriorGenericStatement
import Definitions.hex_26.hex_23.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FinrankFiniteFlatTorsionSubschemeEqCardPoints
import Definitions.hex_5f.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootLinesUnramifiedPrimes
import Theorems.hex_3d.hex_68.Thm_GlobalTheory_CompanionTheory_Ar_Conj_IsMapOf_trans
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_61.hex_3c.Thm_GroundTheory_FunctionField_Pic_deg_mk
import Theorems.hex_20.hex_85.Thm_GroundTheory_FunctionField_Place_ordHom_apply
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GroundTheory.FunctionField.Pic.deg_mk
attribute [local simp] GroundTheory.FunctionField.Place.ordHom_apply



set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Conj.HcptTie
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X} {V : Type} [AddCommGroup V]
  [Module Ω V]
variable {K : Type} [Fintype K] {ι : K → Type} {y : (Σ k, ι k) → Ω}
namespace GlobalTheory.CompanionTheory.Ar.Conj.HcptTie
theorem _root_.solution (q : Cpt ξ) {p : ℕ} (h : InFibre ξ p q) : (p : X.residueField q.1) = 0 := by
  by_contra hne
  have hu : IsUnit (p : X.presheaf.stalk q.1) := by
    by_contra hnu
    apply hne
    have h0 : IsLocalRing.residue (X.presheaf.stalk q.1) (p : X.presheaf.stalk q.1) = 0 :=
      (IsLocalRing.residue_eq_zero_iff _).2 hnu
    exact (map_natCast (IsLocalRing.residue (X.presheaf.stalk q.1)) p).symm.trans h0
  obtain ⟨u, hu⟩ := hu
  have e : genMap ξ q (u : X.presheaf.stalk q.1) = (p : Ω) := by rw [hu, map_natCast]
  have hm : genMap ξ q ((u⁻¹ : (X.presheaf.stalk q.1)ˣ) : X.presheaf.stalk q.1) * (p : Ω) = 1 := by
    rw [← e, ← map_mul, Units.inv_mul, map_one]
  refine h ⟨fun h0 => ?_, ⟨_, e⟩, ⟨_, eq_inv_of_mul_eq_one_left hm⟩⟩
  rw [h0] at hm
  simp at hm
end GlobalTheory.CompanionTheory.Ar.Conj.HcptTie
