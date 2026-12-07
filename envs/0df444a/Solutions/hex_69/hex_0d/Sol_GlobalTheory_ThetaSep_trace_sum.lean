-- Prove2me | solution 1 for GlobalTheory.ThetaSep.trace_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:55:57.177589+00:00
-- url     : https://prove2.me/submissions/ad033fc5-22a5-4ffb-ad3f-97de10a4240e

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_f8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIntegralOfIsCompact
import Definitions.hex_19.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzSpaceTranslateMem
import Definitions.hex_cc.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExpSumCoeffEqZeroOfVanishing
import Definitions.hex_17.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfThetaSumsTranslatesVanish
import Theorems.hex_0e.hex_22.Thm_GlobalTheory_ThetaSep_trA_apply
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
open GlobalTheory GlobalTheory.ThetaSep
variable (F : Type) [Field F] [NumberField F]
namespace GlobalTheory.ThetaSep
theorem _root_.solution {κ ι : Type} [Fintype κ] [Fintype ι] {N : ℕ} (e : κ × ι ≃ Fin N) (b : ι → F) (ξ : κ → F)
    (t : Fin N → ℝ) :
    Algebra.trace ℝ (mixedEmbedding.mixedSpace F) (∑ i, mixedEmbedding F (ξ i) * ∑ k, t (e (i, k)) • mixedEmbedding F (b k)) =
      ∑ j, trA F (ξ (e.symm j).1 * b (e.symm j).2) * t j := by
  rw [← e.sum_comp, Fintype.sum_prod_type, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_smul_comm, LinearMap.map_smul, smul_eq_mul, ← map_mul, Equiv.symm_apply_apply, trA_apply, mul_comm]
end GlobalTheory.ThetaSep
