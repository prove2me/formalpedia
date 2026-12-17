-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.MatchLinear.avg_lin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T18:48:44.028678+00:00
-- url     : https://prove2.me/submissions/9b81feb4-495b-4fd2-b47e-b8d3f07f5bd7

import Mathlib
import Definitions.hex_de.hex_f0.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_MatchT
import Definitions.hex_10.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharpolyNrmLTwConj
import Definitions.hex_65.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularOrbitConjCompactModCentralizerUnitary
import Definitions.hex_76.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalSupportFacts
import Definitions.hex_ff.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueAdmissibleLocalComponentDefiniteUnit
import Definitions.hex_98.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousInvolutiveLocalTransposeInverse
import Definitions.hex_f3.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AvgEqZeroOfInfiniteRange
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_b6.hex_46.Thm_Formalism_FourierDecayAlt_P_LieListProducts_hsum
import Theorems.hex_1c.hex_4a.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_avg
import Theorems.hex_b0.hex_da.Thm_Formalism_FrobeniusOrbits_Principal_sum_comm
import Theorems.hex_54.hex_1a.Thm_GlobalTheory_BCT_avg_eq_of_le_rStab
import Theorems.hex_22.hex_fa.Thm_GlobalTheory_NonGenericCompare_Match_hS
import Theorems.hex_a3.hex_31.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_OSAux_avg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Polynomial Filter
open GlobalTheory.BCT GlobalTheory.UnitaryBC PositivityTheory.Rg.Bc.ArchbcB.B PositivityTheory.Rg.BcB.F.MT
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MatchLinear
namespace GlobalTheory.CompanionTheory.MatchLinear
theorem _root_.solution {H : Type} [Group H] (S : Subgroup H) (hS : S.index ≠ 0) {J : Type} [Fintype J] (a : J → ℂ)
    (u : J → H → ℂ) (hu : ∀ j, S ≤ rStab (u j)) :
    avg (fun h => ∑ j, a j * u j h) = ∑ j, a j * avg (u j) := by
  have hsum : S ≤ rStab (fun h => ∑ j, a j * u j h) := fun k hk => show ∀ x, _ from fun x =>
    Finset.sum_congr rfl fun j _ => by rw [(hu j hk : ∀ x, u j (x * k) = u j x) x]
  haveI : S.FiniteIndex := ⟨hS⟩
  haveI : Finite (H ⧸ S) := Subgroup.finite_quotient_of_finiteIndex
  letI : Fintype (H ⧸ S) := Fintype.ofFinite _
  rw [avg_eq_of_le_rStab _ _ S hsum hS, finsum_eq_sum_of_fintype, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [avg_eq_of_le_rStab _ _ S (hu j) hS, finsum_eq_sum_of_fintype, ← Finset.mul_sum]
  ring
end GlobalTheory.CompanionTheory.MatchLinear
