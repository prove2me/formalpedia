-- Prove2me | solution 1 for PositivityTheory.RgUd.Exp.Asm.asmZero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T22:54:15.836897+00:00
-- url     : https://prove2.me/submissions/34767f5f-a0ed-48a8-81bb-6f720ec0ff94

import Definitions.hex_ba.hex_5c.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_GenericIrreducibility_CentralProd2
import Definitions.hex_96.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductTransposeInverseDualReverse
import Definitions.hex_08.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitarisableSegmentTwistPrecedesAddOneLe
import Definitions.hex_55.hex_d5.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__IsComplementaryProductOfIsCuspidal_082c08aa1e1eebec
import Definitions.hex_32.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NontrivialTwJacquetOfSurjective
import Definitions.hex_8b.hex_34.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_GenericIrreducibility_CentralCharacterZero_AsmCentralZero
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_27.hex_e6.Thm_GlobalTheory_LocGL_exists_uniformizer
import Theorems.hex_b7.hex_75.Thm_GlobalTheory_ProdReorder_Commutes_symm
import Theorems.hex_0a.hex_2a.Thm_GlobalTheory_Published_JacquetShalikaLocalBound_exists_uniformizer
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_98.hex_c4.Thm_GlobalTheory_SplitWeil_nabs_eq_one_iff
import Theorems.hex_60.hex_be.Thm_P2M_GlobalTheory_SplitWeil_nabs_pos__162ed63212bf
import Theorems.hex_55.hex_0c.Thm_Reformulated_AutPerF_BdRPlus_log_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Exp PositivityTheory.RgUd.Exp.Asm
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.RgUd.Exp.Asm
theorem _root_.solution (ω : kˣ →* ℂˣ) (m : ℕ) (hm : 0 < m) (s : ℝ)
    (hn : ∀ z, ‖(ω z : ℂ)‖ = nabs k z ^ ((m : ℝ) * s)) (h1 : ∀ z, ‖(ω z : ℂ)‖ = 1) : s = 0 := by
  obtain ⟨ϖ, hϖ⟩ := GlobalTheory.LocGL.exists_uniformizer k
  have hne : nabs k ϖ ≠ 1 := fun e => uniformizer_lt_one.ne (hϖ ▸ (nabs_eq_one_iff ϖ).1 e)
  have hpos := nabs_pos' k ϖ
  have h2 : nabs k ϖ ^ ((m : ℝ) * s) = 1 := (hn ϖ).symm.trans (h1 ϖ)
  have h3 : (m : ℝ) * s * Real.log (nabs k ϖ) = 0 := by
    have := congrArg Real.log h2
    rwa [Real.log_rpow hpos, Real.log_one] at this
  have hL0 : Real.log (nabs k ϖ) ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hpos hne
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  rcases mul_eq_zero.1 h3 with h | h
  · exact (mul_eq_zero.1 h).resolve_left hm'
  · exact absurd h hL0
end PositivityTheory.RgUd.Exp.Asm
