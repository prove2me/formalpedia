-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.HaSteps.SlopeTestRemainingChoices.lattice_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:18:02.842697+00:00
-- url     : https://prove2.me/submissions/16b8d104-51cb-4137-98b0-699da386b922

import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_ca.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocallyFreeTestPointMembership
import Definitions.hex_47.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MemOfTestIdeal
import Definitions.hex_df.hex_48.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PowSpanLocFreeBaseChange
import Definitions.hex_3f.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeGoodBaseChange
import Definitions.hex_df.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_KernelGraphBaseChangeHolds
import Definitions.hex_a4.hex_51.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeSecondGoodness
import Definitions.hex_4b.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HodgeAnnihilatorLatticeHolds
import Definitions.hex_5e.hex_70.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HodgeDivisorIdealLattice
import Theorems.hex_91.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_Num_HaSteps_SlopeTestRemainingChoices_mem_span
import Theorems.hex_60.hex_a1.Thm_GlobalTheory_CompanionTheory_Ar_GraphRestrict_main
import Theorems.hex_8b.hex_02.Thm_GlobalTheory_CompanionTheory_Ar_Num_HaLattice_main
import Theorems.hex_67.hex_46.Thm_GlobalTheory_CompanionTheory_Ar_Num_LatticeGoodBaseChange_main
import Theorems.hex_45.hex_35.Thm_GlobalTheory_CompanionTheory_Ar_Num_LatticeGoodness_KerBC_main
import Theorems.hex_7f.hex_61.Thm_GlobalTheory_CompanionTheory_Ar_Num_LatticeGoodness_KerFree_main
import Theorems.hex_b8.hex_fc.Thm_GlobalTheory_CompanionTheory_Ar_Num_LatticeGoodness_StepIdeal_main
import Theorems.hex_ea.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_Num_LatticeGoodness_main
import Theorems.hex_f3.hex_6d.Thm_GlobalTheory_CompanionTheory_Ar_Num_LocFreeExt_main
import Theorems.hex_d6.hex_8b.Thm_GlobalTheory_CompanionTheory_Ar_Num_LocFreeKernel_main
import Theorems.hex_6a.hex_53.Thm_GlobalTheory_CompanionTheory_Ar_Num_LocFreeProj_main
import Theorems.hex_02.hex_82.Thm_GlobalTheory_CompanionTheory_Ar_Num_LocFreeSchanuel_main
import Theorems.hex_91.hex_88.Thm_PositivityTheory_Xgn_A_graph_restrict_bc_mem_span
import Theorems.hex_6b.hex_c7.Thm_PositivityTheory_Xgn_KernelLatticeBaseChange_mem_span


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Num
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.HaSteps GlobalTheory.CompanionTheory.Ar.Num.HaSteps.SlopeTestRemainingChoices
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω]
namespace GlobalTheory.CompanionTheory.Ar.Num.HaSteps.SlopeTestRemainingChoices
theorem _root_.solution (R : Subalgebra o Ω) (p : ℕ) (hp : p.Prime) (hp0 : (p : Ω) ≠ 0)
    (hN : IsNoetherianRing R) (hF : IsFractionRing R Ω) (hI : IsIntegrallyClosedIn R Ω)
    {k N : ℕ} (L A B : AddSubgroup (Fin k → Ω)) (hB : LocFree R N B) (hA : A ≤ L)
    (hm : mulLat (p : Ω) L ≤ B)
    (h : ∀ (C : Type) [Field C] [Algebra o C] [Algebra Ω C] [IsScalarTower o Ω C] (RC : Subalgebra o C),
      IsTestPt p R RC → spanOver RC (bcMap Ω C (Fin k) '' A) = spanOver RC (bcMap Ω C (Fin k) '' B)) :
    A ≤ B := by
  intro v hv
  refine GlobalTheory.CompanionTheory.Ar.Num.HaLattice.main R p hp hp0 hN hF hI N B hB v ⟨1, ?_⟩ ?_
  · rw [pow_one]
    exact hm ⟨v, hA hv, rfl⟩
  · intro C _ _ _ _ RC hRC
    rw [← h C RC hRC]
    exact mem_span RC ⟨v, hv, rfl⟩
end GlobalTheory.CompanionTheory.Ar.Num.HaSteps.SlopeTestRemainingChoices
