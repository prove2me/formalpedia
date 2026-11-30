-- Prove2me | solution 1 for GlobalTheory.MixModel.HypDec.mem_NFlag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:49:00.580165+00:00
-- url     : https://prove2.me/submissions/c22866cf-737f-4f65-8b24-54af874adc1c

import Mathlib
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_c8.hex_bb.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedBessel
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_ce.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Spaces
import Definitions.hex_de.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ComplexEmbeddingHermitianQuadrupleSum
import Definitions.hex_4d.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsNormaliseMeanSquareOfCocompact
import Definitions.hex_10.hex_06.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EmbeddingXiZeroNeZero
import Definitions.hex_d4.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_CovolOneIntegralAdd
import Definitions.hex_f6.hex_55.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ContinuousResTSymm
import Definitions.hex_4d.hex_db.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittDecompProjAnisotropicAnisotropicEmbedding
import Definitions.hex_b7.hex_83.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittHyperbolicAnisotropicCommuteLevi
import Theorems.hex_a0.hex_c1.Thm_GlobalTheory_MixModel_HypDec_mulVec_perp
import Theorems.hex_17.hex_68.Thm_GlobalTheory_MixModel_HypDec_pY_ratV
import Theorems.hex_1f.hex_18.Thm_GlobalTheory_MixModel_HypDec_subOne_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.MixModel
variable {D : D7}
open GlobalTheory.MixModel.HypDec
variable {S S₀ : HSp D} {ρ : ℕ} (d : HypDec S S₀ ρ)
namespace GlobalTheory.MixModel.HypDec
theorem _root_.solution {g : GA D S} {u : GL (Fin ρ) (AE D)} (hu : u ∈ upperUni ρ (AE D)) {b : Mx D ρ S₀.rank}
    (hX : mt S g ⬝ d.jX = d.jX ⬝ u.1) (h0 : mt S g ⬝ d.j0 = d.j0 + d.jX ⬝ b) : g ∈ NFlag S d.e := by
  have h1 : subOne S g ⬝ d.jX = d.jX ⬝ (u.1 - 1) := by rw [subOne_mul, hX, Matrix.mul_sub, Matrix.mul_one]
  have h2 : subOne S g ⬝ d.j0 = d.jX ⬝ b := by rw [subOne_mul, h0, add_sub_cancel_left]
  refine Subgroup.subset_closure ⟨fun i => ⟨fun j => (u.1 - 1) j i, fun j hj => ?_, ?_⟩,
    fun x hx => ⟨_, d.mulVec_perp h1 h2 _ (d.pY_ratV hx)⟩⟩
  · beta_reduce
    rcases hj.eq_or_lt with rfl | hj
    · rw [Matrix.sub_apply, (hu i i).2, Matrix.one_apply_eq, sub_self]
    · rw [Matrix.sub_apply, (hu j i).1 hj, Matrix.one_apply_ne hj.ne', sub_self]
  · funext k
    exact congrFun (congrFun h1 k) i
end GlobalTheory.MixModel.HypDec
