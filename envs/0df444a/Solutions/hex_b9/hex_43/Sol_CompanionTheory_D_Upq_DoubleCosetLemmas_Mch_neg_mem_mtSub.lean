-- Prove2me | solution 1 for CompanionTheory.D.Upq.DoubleCosetLemmas.Mch.neg_mem_mtSub
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:30:58.084795+00:00
-- url     : https://prove2.me/submissions/fbdcd7a4-ea68-47c2-be4d-87e394f9f2d0

import Definitions.hex_c2.hex_33.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_DoubleCosetLemmas_MatchB
import Definitions.hex_ff.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SatakeDeterminesSphericalHeckeCharacterGL
import Definitions.hex_40.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SatakeVectorIffInverseDoubleCosetsStatement
import Definitions.hex_14.hex_c9.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_DoubleCosetLemmas_DosetIndMemMtSub
import Theorems.hex_de.hex_69.Thm_CompanionTheory_D_Upq_DoubleCosetLemmas_Mch_acts_neg
import Theorems.hex_dc.hex_f5.Thm_CompanionTheory_D_Upq_DoubleCosetLemmas_Mch_heckeVec_central
import Theorems.hex_84.hex_64.Thm_CompanionTheory_D_Upq_DoubleCosetLemmas_Mch_rS_apply
import Theorems.hex_69.hex_73.Thm_CompanionTheory_D_Upq_DoubleCosetLemmas_Mch_rT_apply
import Theorems.hex_8a.hex_6e.Thm_CompanionTheory_D_Upq_DoubleCosetLemmas_Mch_seg_prod
import Theorems.hex_0e.hex_a9.Thm_CompanionTheory_D_Upq_DoubleCosetLemmas_Mch_sphericalVector_fixed_left
import Theorems.hex_81.hex_0f.Thm_CompanionTheory_D_Upq_DoubleCosetLemmas_Mch_sphericalVector_fixed_right
import Theorems.hex_5e.hex_05.Thm_CompanionTheory_D_Upq_DoubleCosetLemmas_Mch_wt_const
import Theorems.hex_66.hex_e7.Thm_Formalism_UG_Final_DosetIndMem
import Theorems.hex_e7.hex_be.Thm_GlobalTheory_WeylGL_tor_const_comm
import Theorems.hex_2d.hex_8e.Thm_GlobalTheory_WeylGL_tor_val
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.Upq CompanionTheory.D.Upq.DoubleCosetLemmas CompanionTheory.D.Upq.DoubleCosetLemmas.Mch
open NumberField IsDedekindDomain Matrix Formalism.UG GlobalTheory.PRep GlobalTheory.LFun GlobalTheory.LGrp GlobalTheory.WeylGL
open GlobalTheory.LFun.SatCompare GlobalTheory.CompanionTheory.Ipf.Val
open GlobalTheory.SplitHecke (IntM GInt Hk Reps tr yw nKer)
variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)}
local notation "𝒪" => HeightOneSpectrum.adicCompletionIntegers K v
theorem solution {c t : ℕ} {ϖ : Cv v} (hu : IsUnifV K v ϖ) (h0 : ϖ ≠ 0) :
    dosetInd ℂ (KGL v (c + t)) (tor h0 fun _ => -1) ∈ mtSub v c t := by
  refine ⟨dosetInd ℂ (KGL v c) (tor h0 fun _ => -1), Final.DosetIndMem _ _ ℂ _,
    Final.DosetIndMem _ _ ℂ _, ?_, fun B _ => ⟨_, acts_neg hu h0 B, ?_⟩⟩
  · rw [heckeVec_central (sphericalVector_fixed_left _ _) (tor_const_comm h0 (-1)),
      heckeVec_central (sphericalVector_fixed_right _ _) (tor_const_comm h0 (-1))]
    funext y
    rw [rT_apply, rS_apply, wt_const, wt_const, mul_comm (c : ℝ)]
    congr 2
    ext i j
    simp [tor_val, diagonal_mul, mul_diagonal, mul_comm]
  · have := acts_neg (m := c + t) hu h0 (B + seg v 1 t)
    rwa [Multiset.prod_add, seg_prod, mul_one] at this
