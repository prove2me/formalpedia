-- Prove2me | solution 1 for GlobalTheory.IwLineGen.exists_nat_smul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T06:40:09.75657+00:00
-- url     : https://prove2.me/submissions/2fc1edab-3e4d-496a-891d-08aeac5ab56c

import Mathlib
import Definitions.hex_df.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipParLeUnipFlag
import Definitions.hex_86.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ConstTermOnMulLeftOfNormalizer
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_7c.hex_fc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LanglandsSquareIntegrable_df33a606a46bb65f
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_ca.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneOrthogonalGramRestrictionStatement
import Definitions.hex_44.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsConstAlong
import Definitions.hex_a4.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousToGAd
import Definitions.hex_b3.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsInd
import Definitions.hex_f8.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsParDec
import Definitions.hex_94.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenIsCompactStab
import Definitions.hex_1f.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_EisensteinMaximalParabolicIff
import Definitions.hex_9a.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMajorantFrameCompactSubgroupLe
import Definitions.hex_7b.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneWittIndexStatement
import Definitions.hex_b1.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneIsotropicBasisStatement
import Definitions.hex_1a.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneComplementDecompositionStatement
import Definitions.hex_b3.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMaximalOrderFiniteAdelesStatement
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteAdeleOrderBezoutStatement
import Definitions.hex_87.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSelfDualLatticeAdelicStatement
import Definitions.hex_75.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneUnitaryStabiliser
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_73.hex_27.Thm_GlobalTheory_Orb_IsGroupCoord_pi
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ComplexConjugate
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.FlagCT GlobalTheory.ThK.FlagPar
noncomputable section
open GlobalTheory GlobalTheory.IwLineGen
open Formalism.UG (cT UJ hform stabGL)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.IwLineGen
theorem _root_.solution {A : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] {R : Subring A}
    (hc : IsCompact (R : Set A)) (hN : ∀ a : A, ∃ N : ℕ, N ≠ 0 ∧ (N : A) * a ∈ R) {n : ℕ} {L : Submodule R (Fin n → A)}
    (hL : IsOpen (L : Set (Fin n → A))) (v : Fin n → A) : ∃ N : ℕ, N ≠ 0 ∧ (N : A) • v ∈ L := by
  choose N hN0 hNv using fun i => hN (v i)
  let K : AddSubgroup (Fin n → A) := AddSubgroup.pi Set.univ fun _ => R.toAddSubgroup
  haveI : CompactSpace K := isCompact_iff_compactSpace.1 (isCompact_univ_pi fun _ => hc)
  have hv : ((∏ i, N i : ℕ) : A) • v ∈ K := fun i _ => by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), Pi.smul_apply, smul_eq_mul, Nat.cast_mul, mul_assoc]
    exact mul_mem (natCast_mem R _) (hNv i)
  let U := L.toAddSubgroup.addSubgroupOf K
  haveI : Finite (K ⧸ U) := AddSubgroup.quotient_finite_of_isOpen U (hL.preimage continuous_subtype_val)
  refine ⟨U.index * ∏ i, N i, mul_ne_zero AddSubgroup.index_ne_zero_of_finite (Finset.prod_ne_zero_iff.2 fun i _ => hN0 i), ?_⟩
  rw [Nat.cast_mul, mul_smul, Nat.cast_smul_eq_nsmul]
  exact U.nsmul_index_mem ⟨_, hv⟩
end GlobalTheory.IwLineGen
