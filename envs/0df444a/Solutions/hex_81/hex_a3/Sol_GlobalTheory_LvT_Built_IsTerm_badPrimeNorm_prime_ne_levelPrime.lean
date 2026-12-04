-- Prove2me | solution 1 for GlobalTheory.LvT.Built.IsTerm.badPrimeNorm_prime_ne_levelPrime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T00:22:23.01431+00:00
-- url     : https://prove2.me/submissions/d6097dc4-c4fd-4d51-9673-061d6ed6950e

import Mathlib
import Definitions.hex_ab.hex_34.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_KerIsTerm
import Definitions.hex_4f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelChainSharpColumnValuationOfPointKernelLiftL
import Definitions.hex_54.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ValuationLeOneOfMemZmu
import Definitions.hex_8b.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AbsNormEqOfSplitFactor
import Definitions.hex_46.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeUnit
import Definitions.hex_cc.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ValuationFinOrderApply
import Definitions.hex_82.hex_37.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnfoldingIsGoodCyclotomicInvariantReferenceLatti
import Definitions.hex_60.hex_20.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_VolqExistsPow
import Definitions.hex_6d.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntOfHomAt
import Definitions.hex_21.hex_09.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ValuationLeOneOfPow
import Definitions.hex_29.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_BadPrimeNormPrimeNeLevelPrime
import Theorems.hex_6f.hex_6b.Thm_Formalism_UG_Final_HeckeUnit
import Theorems.hex_2b.hex_27.Thm_GlobalTheory_ColPeriod_exists_mem_vG
import Theorems.hex_bd.hex_34.Thm_GlobalTheory_ColPeriod_levelPrimes
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.Built GlobalTheory.LvT.Built.IsTerm
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem.Col2 GlobalTheory.LvT GlobalTheory.LvT.Built
open GlobalTheory.ColPeriod GlobalTheory.IndefiniteRowSideFullHecke.FourierColumnIndicator
variable {X : Fields} {Pr : Primes X} {R : Ranks} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ}
  {mu : Tup X.F X.E X.K S} {cst : LocCst X (rowSG Pr sel mu)} {L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K))}
  {G : ChGlob X R.m} {m2 : ℕ} {u : Pr.Word}
namespace GlobalTheory.LvT.Built.IsTerm
theorem _root_.solution (hX : X.Ok) (hPr : Pr.Ok) (hsel : IsSel X sel) (hS : Pr.T u ∈ S) (P : rowSG Pr sel mu) :
    (qOf P.1).Prime ∧ qOf P.1 ≠ Pr.T u := by
  have h := levelPrimes X Pr sel S mu hX hPr hsel P
  refine ⟨h.1.1, fun e => ?_⟩
  by_cases hP : P.1 ∈ Pr.vGs
  · obtain ⟨k, hk⟩ := exists_mem_vG hP
    exact hPr.T_ne_g u k (e.symm.trans (hPr.vG_norm k _ hk))
  · exact h.2 hP (e ▸ hS)
end GlobalTheory.LvT.Built.IsTerm
