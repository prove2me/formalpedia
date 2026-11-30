-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx8.FFl_GGinv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T07:14:31.860055+00:00
-- url     : https://prove2.me/submissions/4893e9b8-4423-4fd0-9d5f-ddc071e8f57f

import Definitions.hex_fe.hex_32.Def_Formalism_HermitianCurvature_StatementQ
import Definitions.hex_12.hex_62.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TransferRtt
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_93.hex_11.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_UnitaryWeylNormalHolds
import Definitions.hex_87.hex_64.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CartanInvolutionConjTransposeMul
import Definitions.hex_e2.hex_b9.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ComplexifiedDerivativeCommutator
import Definitions.hex_6e.hex_32.Def_Formalism_FormalDegreeBessel_FinalWR
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_60.hex_b2.Def_Formalism_YangianSpanCharacter_YangianRelationFirst
import Definitions.hex_01.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FirstEmbeddingOne
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_ff.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwoByOneBlock
import Definitions.hex_48.hex_26.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GammaFamilyCommuteGenerators
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_67.hex_26.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MulIntegralStatement
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Theorems.hex_aa.hex_d2.Thm_Formalism_FourierDecayAlt_P_Qx8_Nlev_last
import Theorems.hex_71.hex_7a.Thm_Formalism_FourierDecayAlt_P_Qx8_GGl_equiv
import Theorems.hex_46.hex_75.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_smul
import Theorems.hex_28.hex_b5.Thm_Formalism_FourierDecayAlt_P_Qx8_GGl_contDiff
import Theorems.hex_a2.hex_8f.Thm_Formalism_FourierDecayAlt_P_Mx3_mono
import Theorems.hex_c1.hex_4c.Thm_Formalism_FourierDecayAlt_P_Mx4_mono
import Theorems.hex_f1.hex_0e.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset MeasureTheory
open scoped ContDiff InnerProductSpace
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx8
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.FourierDecayAlt.M
variable {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} {Wp Wq : Type} [NormedAddCommGroup Wp] [NormedSpace ℂ Wp]
  [NormedAddCommGroup Wq] [NormedSpace ℂ Wq] {π : Mx k r → (Wp →L[ℂ] Wp)} {π' : Mx k r → (Wq →L[ℂ] Wq)}
namespace Formalism.FourierDecayAlt.P.Qx8
theorem _root_.solution {D : Set (Mx k r)} (hD : IsDom k r z z' (Fin.last r) D) (hGG : ∀ g ∈ D, GGl k r z z' g ≠ 0)
    {J : Mx k r → (Wq →L[ℂ] Wp)} (hJ : J ∈ FFl k r z z' π π' (Fin.last r) D) :
    (fun g => ((GGl k r z z' g : ℝ) : ℂ)⁻¹ • J g) ∈ FFl k r z z' π π' (Fin.last r) D := by
  obtain ⟨h1, h2, h3, h4⟩ := hJ
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g₀ hg₀
    obtain ⟨U, F, hU, hgU, hF, hJF⟩ := h1 g₀ hg₀
    refine ⟨U ∩ D, fun g => ((GGl k r z z' g : ℝ) : ℂ)⁻¹ • F g, hU.inter hD.1, ⟨hgU, hg₀.2⟩, ?_, ?_⟩
    · have ha : ContDiffOn ℝ ∞ (fun g => ((GGl k r z z' g : ℝ) : ℂ)⁻¹) (U ∩ D) :=
        (GGl_contDiff k r z z').contDiffOn.inv fun g hg => by exact_mod_cast hGG g hg.2
      exact ha.smul (hF.mono Set.inter_subset_left)
    · intro g hg hgl
      show _ • J g = _ • F g
      rw [hJF g hg.1 hgl]
  · intro g hg n hn
    rw [Nlev_last hn]
    simp only [one_mul]
    have := h2 g hg 1 (nlev_one _)
    rw [one_mul] at this
    rw [smul_comm, ← this]
  · intro g hg n hn
    rw [Nlev_last hn]
    simp only [mul_one]
    have := h3 g hg 1 (nlev_one _)
    rw [mul_one] at this
    rw [smul_comm, ← this]
  · intro g hg h hh h' hh'
    show _ • J (h * g * h') = _
    rw [GGl_equiv hh hh', h4 g hg h hh h' hh']
    ext v
    simp
end Formalism.FourierDecayAlt.P.Qx8
