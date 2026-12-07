-- Prove2me | solution 1 for GlobalTheory.ConeIntegrand.finK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:32:57.084813+00:00
-- url     : https://prove2.me/submissions/c4c6de21-0537-41b0-a8cd-769fb9a0b613

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_c8.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaStabilizerExistsStatement
import Definitions.hex_ec.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurableThetaSumOfSchrodinger
import Definitions.hex_38.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAEvaluationStabilizerIntegralStatement
import Definitions.hex_a2.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAEvaluationStabilizerVanishingStatement
import Definitions.hex_44.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatIntegrableStatement
import Definitions.hex_09.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigurationStabiliserIntegral
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_72.hex_04.Thm_GlobalTheory_T_theta_stabilizer_exists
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
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.ConeIntegrand
namespace GlobalTheory.ConeIntegrand
theorem _root_.solution : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (a a' : ℕ) (G : Geo σ a a')
    (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W), IsTriple B G X om om' →
    ∀ (K : Subgroup (UA σ G.V.J)) (μK : Measure K), IsStab B K → μK.IsHaarMeasure → IsFiniteMeasure μK := by
  intro hKP F E _ _ _ _ _ σ B a a' G X om om' hT K μK hK hμK
  obtain ⟨K', μK', μ', hK', hc, -, -⟩ := GlobalTheory.T.theta_stabilizer_exists hKP.base F E σ B a G.V _ _ hT.base hT.geo.hV
  have hKK : K = K' := by
    ext g; rw [hK g, hK' g]
  subst hKK
  haveI : CompactSpace K := isCompact_iff_compactSpace.mp hc
  infer_instance
end GlobalTheory.ConeIntegrand
