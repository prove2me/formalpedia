-- Prove2me | solution 1 for GlobalTheory.DblKFin.comm_of_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T13:18:41.854922+00:00
-- url     : https://prove2.me/submissions/a9b00663-9795-4291-bc42-52d3bbcc88c4

import Mathlib
import Definitions.hex_ca.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabiliserArchFiniteDecompositionStatement
import Definitions.hex_cf.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingPairUnfoldingLatticeStatement
import Definitions.hex_35.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingPairUnfoldingOrbitStatement
import Definitions.hex_4e.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingPairUnfoldingMeasureStatement
import Definitions.hex_1c.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingPairStabiliserIntegralStatement
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_44.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAut
import Definitions.hex_ba.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegFamOfContinuousAt
import Definitions.hex_72.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoxC
import Definitions.hex_9d.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingPairGlobalIntegral
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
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
open GlobalTheory.Doubling GlobalTheory.ThK.DblKer
open GlobalTheory.DblDatum
open GlobalTheory.DblDatum
noncomputable section
open GlobalTheory GlobalTheory.DblKFin
namespace GlobalTheory.DblKFin
theorem _root_.solution {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
    {X : Spc F E n} (a f : UA σ X.J) (ha : a ∈ UAt σ X (evI F)) (hf : f ∈ UAt σ X (sndA F)) : a * f = f * a := by
  let e₀ : AF F := ((0 : InfiniteAdeleRing F), (1 : FiniteAdeleRing (𝓞 F) F))
  have h₁ : evI F e₀ = 0 := by
    show InfiniteAdeleRing.ringEquiv_mixedSpace F (0 : InfiniteAdeleRing F) = 0
    exact map_zero _
  have h₂ : sndA F (1 - e₀) = 0 := by
    show (1 - e₀).2 = 0
    show (1 : FiniteAdeleRing (𝓞 F) F) - 1 = 0
    exact sub_self _
  have hx : e₀ • (mat a - 1) = 0 := ha e₀ h₁
  have hy : (1 - e₀) • (mat f - 1) = 0 := hf _ h₂
  have hx' : mat a - 1 = (1 - e₀) • (mat a - 1) := by rw [sub_smul, one_smul, hx, sub_zero]
  have hy' : mat f - 1 = e₀ • (mat f - 1) := by
    rw [sub_smul, one_smul, sub_eq_zero] at hy
    exact hy
  have hxy : (mat a - 1) * (mat f - 1) = 0 := by
    rw [hx', smul_mul_assoc, ← mul_smul_comm, hy, mul_zero]
  have hyx : (mat f - 1) * (mat a - 1) = 0 := by
    rw [hy', smul_mul_assoc, ← mul_smul_comm, hx, mul_zero]
  have hm : mat a * mat f = mat f * mat a := by
    have e1 : mat a * mat f = 1 + (mat a - 1) + (mat f - 1) + (mat a - 1) * (mat f - 1) := by noncomm_ring
    have e2 : mat f * mat a = 1 + (mat a - 1) + (mat f - 1) + (mat f - 1) * (mat a - 1) := by noncomm_ring
    rw [e1, e2, hxy, hyx]
  exact Subtype.ext (Units.ext hm)
end GlobalTheory.DblKFin
