-- Prove2me | solution 1 for GlobalTheory.ZH.WeightBound.pt_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T17:45:13.607563+00:00
-- url     : https://prove2.me/submissions/051e3014-4d9e-410d-b57d-394316b99e21

import Mathlib
import Definitions.hex_1a.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TWMain
import Definitions.hex_fa.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SemistableReduction__SemistableReductionSt_184d2c70c106979e
import Definitions.hex_2d.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_LawsThirdToSixthOfLaws
import Definitions.hex_93.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TwistedPrincipalPolarisationSectionsBaseChange
import Definitions.hex_9d.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ValuationThetaRatioEqBilinear
import Definitions.hex_76.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsBasisOfCoord
import Definitions.hex_a2.hex_25.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ValueAtOrigin
import Definitions.hex_12.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsPrimGenerator
import Definitions.hex_f2.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ValueAtFormalTorsion
import Definitions.hex_33.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TestQuadraticFormEqPsiValuationMul
import Definitions.hex_d9.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGlobalGenerators
import Definitions.hex_21.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaSysFFMemFinitePerpProj
import Definitions.hex_0c.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsTorusPoint
import Definitions.hex_2d.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsRatLog
import Definitions.hex_e2.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UtestGeomNonempty
import Definitions.hex_e5.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsExpandsFAndNuGeOfIsComb
import Definitions.hex_87.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_LinCombValueAct
import Definitions.hex_3d.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NuGeTranslatePullSmul
import Definitions.hex_7c.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsEquivYEqZero
import Definitions.hex_7e.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_EigensectionSupport
import Definitions.hex_b7.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_EqZeroOfSumV
import Definitions.hex_4e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NormVal
import Definitions.hex_ec.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_WeightSpaceValuesIntegralTorsionBoundShortestVec
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_50.hex_8a.Thm_GlobalTheory_AmpleLocal_Sc_zero
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_0b.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_zero
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT GlobalTheory.ZH
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.WeightBound
open Classical GlobalTheory.ZH.GlobalGen
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {S : ThetaSys o Ω} {ρ : S.Real} {p : ℕ} [Fact p.Prime]
  {y₀ : S.R →+* PadicAlgCl p} {u : ρ.UTest p y₀}
namespace GlobalTheory.ZH.WeightBound
theorem _root_.solution (Φ : u.Geom) (a : S.Gam) : Φ.pt (S.r • a) ^ S.N = 1 := by
  have h0 : Φ.pt 0 = 1 := by
    have := Φ.pt_add 0 0
    rw [add_zero] at this
    exact (mul_eq_left.1 this.symm)
  have hn : ∀ (n : ℕ) b, Φ.pt (n • b) = Φ.pt b ^ n := fun n b => by
    induction n with
    | zero => rw [zero_smul, h0, pow_zero]
    | succ n ih => rw [succ_nsmul, Φ.pt_add, ih, pow_succ]
  have : S.N • S.r • a = 0 := by
    rw [smul_smul, Nat.mul_comm S.N S.r, ← Nat.cast_smul_eq_nsmul (ZMod (S.r * S.N)), ZMod.natCast_self, zero_smul]
  rw [← hn, this, h0]
end GlobalTheory.ZH.WeightBound
