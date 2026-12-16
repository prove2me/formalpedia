-- Prove2me | solution 1 for GlobalTheory.TopLevQ.levQTop_eq_twTt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T15:05:49.828049+00:00
-- url     : https://prove2.me/submissions/759ed19e-298d-4565-8cd2-7fd639bfd086

import Mathlib
import Definitions.hex_a0.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_XiAtPenultimateEqXiCpl1
import Definitions.hex_e7.hex_93.Def_Formalism_LocalToGlobal_Columns_KOneCharacterTrivialNearOne
import Definitions.hex_42.hex_1c.Def_Formalism_LocalToGlobal_KernelLattices_TopPin
import Definitions.hex_cc.hex_08.Def_Formalism_LocalToGlobal_Columns_ChainTwTopQ
import Definitions.hex_b3.hex_c7.Def_Formalism_LocalToGlobal_Columns_DiagUnitMemAndNormalizesKOne
import Definitions.hex_b9.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PhiTopTargetTwist
import Definitions.hex_5e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_BlockExtMemTwistedK1Statement
import Definitions.hex_9f.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PrincipalCongruenceLeTwistedK1Statement
import Definitions.hex_d1.hex_60.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TwistedK1BlockDecompositionStatement
import Definitions.hex_29.hex_63.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RowTypeCharacterBlockSumOneEqStatement
import Definitions.hex_b8.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelQuotientEqTwistedTop
import Theorems.hex_2e.hex_4b.Thm_GlobalTheory_TopLevQ_level_congruence_eq_twisted_k1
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.Mem.Col2 GlobalTheory.TopStep
open GlobalTheory GlobalTheory.TopLevQ
namespace GlobalTheory.TopLevQ
theorem _root_.solution : ∀ (X : Fields) (Pr : Primes X) (R : Ranks) (Ch : Chars X Pr R.m) (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) (S : Set ℕ) (mu : Tup X.F X.E X.K S), X.Ok → Pr.Ok → IsSel X sel → (∀ i, Pr.g i ∈ S) → (∀ v, Pr.T v ∈ S) → levQTop R sel mu (4 * R.m) = twTt (R := R) sel mu R.m := by
  intro X Pr R _ sel S mu hX hPr hsel _ _
  funext Q
  have hu : ((qOf Q.1 : ℕ) : 𝓞 X.E) ∉ Q.1.asIdeal ^ 2 :=
    (GlobalTheory.ColPeriod.levelPrimes X Pr sel S mu hX hPr hsel ⟨Q.1, by classical exact Finset.mem_union_right _ Q.2⟩).1.2
  exact level_congruence_eq_twisted_k1 Q.1 hu _ (N_m_succ R) R.r (R.m * R.t) (4 * R.m) (rank_X'_eq R)
end GlobalTheory.TopLevQ
