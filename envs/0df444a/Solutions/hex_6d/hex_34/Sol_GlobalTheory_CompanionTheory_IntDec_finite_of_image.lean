-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.IntDec.finite_of_image
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T22:26:05.37479+00:00
-- url     : https://prove2.me/submissions/3663807f-acea-4c84-a02d-f770dae08a45

import Mathlib
import Definitions.hex_d3.hex_b1.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_LeviOf
import Definitions.hex_75.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinsumOutOfLe
import Definitions.hex_a3.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousBlkOneVal
import Definitions.hex_7a.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ComapUNAndMapSM
import Definitions.hex_7e.hex_84.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HintEqOfLe
import Definitions.hex_b7.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsBlocksOfUpper
import Definitions.hex_81.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumParabolicQuotientFubini
import Definitions.hex_b9.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviProjectionMaximalCompact
import Definitions.hex_92.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarIntegralNormalizedIntegralMatricesTwoSidedMu
import Definitions.hex_32.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasCompactSupportTwistedConstantTermSplitPlace
import Definitions.hex_e4.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockUpperTimesUnipotentMulBlockDiagonal
import Definitions.hex_1f.hex_84.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeCosetSumCompact
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT PositivityTheory.Rg.BcN.F2
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IntDec
variable {G : Type} [Group G]
namespace GlobalTheory.CompanionTheory.IntDec
theorem _root_.solution {S K : Subgroup G} (hSK : S ≤ K) (hfin : S.relIndex K ≠ 0) (A : Set (G ⧸ S))
    (hA : ((fun q : G ⧸ S => (QuotientGroup.mk q.out : G ⧸ K)) '' A).Finite) : A.Finite := by
  have hm' : Nat.card (K ⧸ S.subgroupOf K) ≠ 0 := hfin
  haveI : Finite (K ⧸ S.subgroupOf K) := Nat.finite_of_card_ne_zero hm'
  let e := Subgroup.quotientEquivProdOfLE hSK
  have hfst : ∀ q : G ⧸ S, (e q).1 = (QuotientGroup.mk q.out : G ⧸ K) := by
    intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    have h1 : (e (g : G ⧸ S)).1 = (g : G ⧸ K) := rfl
    rw [h1]
    exact QuotientGroup.eq.2 (hSK (QuotientGroup.eq.1 (QuotientGroup.out_eq' (g : G ⧸ S)).symm))
  refine ((hA.prod (Set.finite_univ (α := K ⧸ S.subgroupOf K))).preimage e.injective.injOn).subset ?_
  intro q hq
  exact ⟨⟨q, hq, (hfst q).symm⟩, Set.mem_univ _⟩
end GlobalTheory.CompanionTheory.IntDec
