-- Prove2me | solution 1 for GlobalTheory.TopInt.topInt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T09:25:15.013063+00:00
-- url     : https://prove2.me/submissions/b3753548-9806-4e27-ab84-1d2786cc9b8e

import Mathlib
import Definitions.hex_42.hex_1c.Def_Formalism_LocalToGlobal_KernelLattices_TopPin
import Definitions.hex_f5.hex_3b.Def_Formalism_LocalToGlobal_KernelLattices_FirstKernelLawReading
import Definitions.hex_d5.hex_7f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PeriodLatticeFinitelyGenerated
import Definitions.hex_e8.hex_66.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NatCastMemOfPrimeDvdAbsNorm
import Definitions.hex_79.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChainLocalDataIntegralOffLevels
import Definitions.hex_b5.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LastStepDataIntegralAwayFromLevels
import Definitions.hex_fe.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LastStepKernelDataIntegralAwayFromLevels
import Theorems.hex_39.hex_a6.Thm_GlobalTheory_TopInt_xiTop_intOff
import Theorems.hex_c5.hex_a4.Thm_GlobalTheory_CplTwoInt_ftY_intOff
import Theorems.hex_13.hex_a7.Thm_GlobalTheory_CplTwoInt_intOff_prod
import Theorems.hex_bf.hex_0d.Thm_GlobalTheory_CplTwoInt_repY_mem
import Theorems.hex_f5.hex_10.Thm_GlobalTheory_CplTwoInt_smul_symm_mem
import Theorems.hex_27.hex_74.Thm_GlobalTheory_PhiRootVal_phiGS_root
import Theorems.hex_18.hex_7b.Thm_GlobalTheory_PhiRootVal_phiG_root
import Theorems.hex_3a.hex_e3.Thm_GlobalTheory_PhiRootVal_phiQ_root


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Col Formalism.HermitianLatticesTheory Formalism.L2.DIV Classical
open GlobalTheory GlobalTheory.TopInt
open GlobalTheory.PhiRootVal (RootOrZero phiGS_root phiG_root phiQ_root)
open GlobalTheory.CplTwoInt (intOff_prod ftY_intOff smul_symm_mem repY_mem)
namespace GlobalTheory.TopInt
theorem _root_.solution : ∀ (D : D7) (L : SizeData₂ D) (hT : GatTies D) (Gi : G.Inst D L) (Gl : G.LatInst D) (K : G.Consts) (Y : DivX D) (cX : ExtraC) (ex : Extra D L hT Gi Gl K Y cX) (t : KerEntTied ex), t.TopPinned → t.TopInt := by
  intro D L hT Gi Gl K Y cX ex t hTop u μ c c' _ x
  obtain ⟨-, -, pt, ix, yb, pT, -, hyb, -, -, hpin, -, -⟩ := hTop u μ
  rw [hpin.2 c c' x]
  exact xiTop_intOff D L hT Gi Gl K Y cX ex t u μ _ _ _ _ _ (hyb c)
end GlobalTheory.TopInt
