-- Prove2me | solution 1 for GlobalTheory.ExtCore.exists_latEmb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T06:27:52.116393+00:00
-- url     : https://prove2.me/submissions/74614e36-873a-446e-9427-159afddb56c4

import Mathlib
import Definitions.hex_7e.hex_50.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_MarkSpec
import Definitions.hex_12.hex_99.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_Hat1
import Definitions.hex_eb.hex_29.Def_Formalism_LocalToGlobal_ProjectiveLattices_FreeBridge
import Definitions.hex_60.hex_4d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ComponentWModel
import Definitions.hex_2a.hex_85.Def_Formalism_LocalToGlobal_ProjectiveLattices_NormLaws
import Definitions.hex_aa.hex_64.Def_Formalism_LocalToGlobal_ProjectiveLattices_VolProofs
import Definitions.hex_5c.hex_72.Def_Formalism_LocalToGlobal_ProjectiveLattices_DatProofs
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_53.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Landherr__ExistsNormTensor_9eff20d6b37353d0
import Definitions.hex_4d.hex_15.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspMulOf
import Definitions.hex_e6.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_SiegelSpaceAlgebraHolds
import Definitions.hex_13.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedPointReducedFromTestRing
import Definitions.hex_74.hex_93.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CuspFormsDominantWeightFiniteDimensional
import Definitions.hex_e7.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedModuliAlgebraicLawsChartWeightIntegrality
import Definitions.hex_1d.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IntAll
import Definitions.hex_ca.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IntegralAlgebraicFramedPointExists
import Definitions.hex_e8.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ReadingLinearIndependentAndInjective
import Definitions.hex_fd.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LevelGoodAndSign
import Definitions.hex_90.hex_59.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PrimeOfBetween
import Definitions.hex_35.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsLevelSubgroup
import Definitions.hex_2d.hex_31.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ConjEquivApply
import Definitions.hex_57.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_NegIndexTransposeOfHasSignature
import Definitions.hex_1d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CuspL2AndDefinite
import Definitions.hex_80.hex_40.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LatticeEmbeddingTraceFormStatement
import Definitions.hex_f9.hex_64.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsUnfNonemptyFrame
import Definitions.hex_11.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_NormEmbeddingHostFormConstantEq
import Theorems.hex_5e.hex_fe.Thm_Formalism_L2_Pj_LieAlg_herm
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_7e.hex_84.Thm_GlobalTheory_RecDict_exists_latEmb_sign_one
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj
open AlgebraicGeometry CategoryTheory Limits ReciprocityTheory.ChartRestriction.G.Semi
open scoped TensorProduct Topology
open GlobalTheory.RecDict
open GlobalTheory GlobalTheory.ExtCore
namespace GlobalTheory.ExtCore
theorem _root_.solution (D : D7) (Q : Par D) (hQ : Q.Pins) (j : ℕ) :
    ∃ ι₀ : (Q.Dw j).La →ₗ[𝓞 D.host.E] (Fin D.R.r → D.host.E), ∀ hj : InR D j,
      let io := LinearMap.funLeft (𝓞 D.host.E) D.host.E (Fin.cast (D.sp.W_rank j hj.1 hj.2)) ∘ₗ ι₀
      LatEmb (D.sp.W j) io ∧ LatIsom (D.sp.W j) (Q.Dw j).EF io ∧
        ∀ x y, (((Q.Dw j).EF x y : ℤ) : ℚ) = Algebra.trace ℚ D.host.E (-(-D.host.xi0) *
          herm (gmW (D.sp.W j) (D.sp.W_rank j hj.1 hj.2)) (io x ∘ Fin.cast (D.sp.W_rank j hj.1 hj.2).symm)
            (io y ∘ Fin.cast (D.sp.W_rank j hj.1 hj.2).symm)) := by
  by_cases hj : InR D j
  · obtain ⟨io, h1, h2, -, -, -, h3⟩ := GlobalTheory.RecDict.exists_latEmb_sign_one D Q hQ j hj
    refine ⟨LinearMap.funLeft (𝓞 D.host.E) D.host.E (Fin.cast (D.sp.W_rank j hj.1 hj.2).symm) ∘ₗ io, fun hj' => ?_⟩
    have he : LinearMap.funLeft (𝓞 D.host.E) D.host.E (Fin.cast (D.sp.W_rank j hj'.1 hj'.2)) ∘ₗ
        (LinearMap.funLeft (𝓞 D.host.E) D.host.E (Fin.cast (D.sp.W_rank j hj.1 hj.2).symm) ∘ₗ io) = io := by
      ext x i
      rfl
    intro io'
    have : io' = io := he
    rw [this]
    exact ⟨h1, h2, h3⟩
  · exact ⟨0, fun h => absurd h hj⟩
end GlobalTheory.ExtCore
