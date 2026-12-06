-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.IntDec.iwasawa_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T02:13:12.986247+00:00
-- url     : https://prove2.me/submissions/16ea093e-2bf6-441f-a1ee-6f74e9a72574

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
import Theorems.hex_74.hex_f0.Thm_GlobalTheory_CompanionTheory_IntDec_out_inv
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_5d.hex_55.Thm_GlobalTheory_CompanionTheory_IwaBlock_iwasawa_parabolic
import Theorems.hex_7c.hex_59.Thm_GlobalTheory_CompanionTheory_LeviInt_comap_uN_and_map_sM
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_16.hex_46.Thm_GlobalTheory_LeviFubini_exists_uN
import Theorems.hex_eb.hex_e8.Thm_GlobalTheory_LeviFubini_levH_mem_KGL_of_mem
import Theorems.hex_d9.hex_be.Thm_GlobalTheory_LeviFubini_levH_sM
import Theorems.hex_c3.hex_b5.Thm_GlobalTheory_LeviFubini_levH_uN
import Theorems.hex_78.hex_1c.Thm_GlobalTheory_LeviFubini_sM_mul_uN
import Theorems.hex_db.hex_17.Thm_GlobalTheory_LeviFubini_uN_injective
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_23.hex_71.Thm_GlobalTheory_split_quotient_finsum_regroup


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
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b n : ℕ}
namespace GlobalTheory.CompanionTheory.IntDec
theorem _root_.solution (h : a + b = n) (w : Pl E) (Ψ : GLw n w → ℂ) (hΨ : GlobalTheory.LFun.KGL w n ≤ rStab Ψ)
    (hfin : {p : GLw n w ⧸ GlobalTheory.LFun.KGL w n | Ψ p.out ≠ 0}.Finite) :
    ∑ᶠ p : GLw n w ⧸ GlobalTheory.LFun.KGL w n, Ψ p.out =
      ∑ᶠ c : (GLw a w × GLw b w) ⧸ (GlobalTheory.LFun.KGL w a).prod (GlobalTheory.LFun.KGL w b),
        ∑ᶠ x : Multiplicative (Matrix (Fin a) (Fin b) (w.adicCompletion E)) ⧸ intMat a b w,
          Ψ (blk h w c.out (Multiplicative.toAdd x.out)) := by
  obtain ⟨hN, hM⟩ := GlobalTheory.CompanionTheory.LeviInt.comap_uN_and_map_sM E a b n h w
  let P := GlobalTheory.LeviFubini.parB h w
  let KP : Subgroup P := (GlobalTheory.LFun.KGL w n).subgroupOf P
  let ι : P ⧸ KP → GLw n w ⧸ GlobalTheory.LFun.KGL w n := fun q => QuotientGroup.mk (q.out : GLw n w)
  have hι : Function.Bijective ι := by
    constructor
    · intro q q' hqq
      have h1 : ((q.out : GLw n w))⁻¹ * (q'.out : GLw n w) ∈ GlobalTheory.LFun.KGL w n := QuotientGroup.eq.1 hqq
      rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' q']
      exact QuotientGroup.eq.2 h1
    · intro p
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective p
      obtain ⟨m, Y, k, hk, rfl⟩ := GlobalTheory.CompanionTheory.IwaBlock.iwasawa_parabolic E n a b h w g
      refine ⟨QuotientGroup.mk ⟨blk h w m Y, GlobalTheory.LeviFubini.blk_mem h w m Y⟩, ?_⟩
      obtain ⟨⟨y, hy⟩, hy'⟩ := QuotientGroup.mk_out_eq_mul KP ⟨blk h w m Y, GlobalTheory.LeviFubini.blk_mem h w m Y⟩
      refine QuotientGroup.eq.2 ?_
      rw [hy']
      have hy2 : (y : GLw n w) ∈ GlobalTheory.LFun.KGL w n := hy
      have e : (blk h w m Y * (y : GLw n w))⁻¹ * (blk h w m Y * k) = (y : GLw n w)⁻¹ * k := by group
      show (blk h w m Y * (y : GLw n w))⁻¹ * (blk h w m Y * k) ∈ GlobalTheory.LFun.KGL w n
      rw [e]
      exact mul_mem (inv_mem hy2) hk
  have hterm : ∀ q : P ⧸ KP, Ψ (ι q).out = Ψ (q.out : GLw n w) := fun q => out_inv hΨ _
  have hfinP : {q : P ⧸ KP | Ψ (q.out : GLw n w) ≠ 0}.Finite := by
    refine (hfin.preimage hι.1.injOn).subset fun q hq => ?_
    show Ψ (ι q).out ≠ 0
    rw [hterm]
    exact hq
  have e1 : ∑ᶠ p : GLw n w ⧸ GlobalTheory.LFun.KGL w n, Ψ p.out = ∑ᶠ q : P ⧸ KP, Ψ (q.out : GLw n w) :=
    (finsum_comp (g := fun p : GLw n w ⧸ GlobalTheory.LFun.KGL w n => Ψ p.out) ι hι).symm.trans (finsum_congr hterm)
  have hl : KP.map (GlobalTheory.LeviFubini.levH h w) ≤ (GlobalTheory.LFun.KGL w a).prod (GlobalTheory.LFun.KGL w b) := by
    rintro _ ⟨p, hp, rfl⟩
    exact GlobalTheory.LeviFubini.levH_mem_KGL_of_mem E a b n h w p hp
  have e2 := GlobalTheory.split_quotient_finsum_regroup P (GLw a w × GLw b w)
    (Multiplicative (Matrix (Fin a) (Fin b) (w.adicCompletion E))) ℂ (GlobalTheory.LeviFubini.levH h w)
    (GlobalTheory.LeviFubini.sM h w) (GlobalTheory.LeviFubini.uN h w) (GlobalTheory.LeviFubini.levH_sM h w) (GlobalTheory.LeviFubini.levH_uN h w)
    (GlobalTheory.LeviFubini.uN_injective h w) (GlobalTheory.LeviFubini.exists_uN h w) KP
    ((GlobalTheory.LFun.KGL w a).prod (GlobalTheory.LFun.KGL w b)) hM hl (fun p => Ψ p)
    (fun p q hq => hΨ hq (p : GLw n w)) hfinP
  have hN' : KP.comap (GlobalTheory.LeviFubini.uN h w) = intMat a b w := hN
  rw [hN'] at e2
  refine e1.trans (e2.trans (finsum_congr fun c => finsum_congr fun x => ?_))
  exact congrArg Ψ (GlobalTheory.LeviFubini.sM_mul_uN h w _ _)
end GlobalTheory.CompanionTheory.IntDec
