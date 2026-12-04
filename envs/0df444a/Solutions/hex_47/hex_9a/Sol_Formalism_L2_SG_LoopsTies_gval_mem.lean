-- Prove2me | solution 1 for Formalism.L2.SG.LoopsTies.gval_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T01:27:34.331521+00:00
-- url     : https://prove2.me/submissions/f94689ad-d2fd-428c-9563-143fb7737076

import Mathlib
import Definitions.hex_02.hex_9b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LoopsFinal
import Definitions.hex_32.hex_f7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StepNormOneOfLeaves
import Definitions.hex_2c.hex_de.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_WeightConstA
import Definitions.hex_d3.hex_8a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_ProdMaxGzInvLe
import Definitions.hex_ab.hex_3b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LoopsEv
import Definitions.hex_ae.hex_06.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormChainLemmas
import Definitions.hex_b8.hex_6c.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_SiegelMassRatioOfLI
import Definitions.hex_a3.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GramFlagFamilyOfDetProduct
import Definitions.hex_ad.hex_04.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LoopsTies
import Theorems.hex_ee.hex_55.Thm_Formalism_L2_SG_LoopsTies_leadMinor_mem
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_6c.hex_d2.Thm_Formalism_L2_SG_NGCut_LeadingMinorIntegrality_star_mem_pow
import Theorems.hex_e6.hex_97.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_c1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.PackageTie2
  Formalism.L2.SG.TermTieOf Formalism.L2.SG.LoopTieOf Formalism.L2.SG.LoopsFinal Formalism.L2.SG.NGCut.LeadingMinorIntegrality
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LoopsTies
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.L2.SG.LoopsTies
theorem _root_.solution (T : TermTie D) {u u' : D.what₂.Word} (t : D.s.Term u u')
    (hX : XLam (T.abelian₂ t) (T.fl t) = XS D (T.fl t).fl) (hX' : XLam (T.abelian₂ t) (T.fl' t) = XS D (T.fl' t).fl) :
    ∃ o ∈ dI D ^ (2 * (D.R.rS * (D.R.rS + 1))), (o : D.host.E) = Gval (T.fl t) (T.fl' t) := by
  set N := D.R.rS * (D.R.rS + 1) with hN
  obtain ⟨o1, ho1, e1⟩ := leadMinor_mem T t hX hX' (D.R.rS + 1) le_rfl
  obtain ⟨o2, ho2, e2⟩ := leadMinor_mem T t hX hX' D.R.rS (Nat.le_succ _)
  have x1 : (D.R.rS + 1) * (2 * D.R.rS + 1 - (D.R.rS + 1)) = N := by
    rw [hN, show 2 * D.R.rS + 1 - (D.R.rS + 1) = D.R.rS by omega, mul_comm]
  have x2 : D.R.rS * (2 * D.R.rS + 1 - D.R.rS) = N := by
    rw [hN, show 2 * D.R.rS + 1 - D.R.rS = D.R.rS + 1 by omega]
  rw [x1] at ho1
  rw [x2] at ho2
  obtain ⟨s1, hs1, es1⟩ := star_mem_pow N o1 ho1
  obtain ⟨s2, hs2, es2⟩ := star_mem_pow N o2 ho2
  refine ⟨o1 * s1 - ((Tu D u : ℕ) * (Tu D u' : ℕ) : 𝓞 D.host.E) * (o2 * s2), ?_, ?_⟩
  · rw [two_mul, pow_add]
    exact Ideal.sub_mem _ (Ideal.mul_mem_mul ho1 hs1) (Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul ho2 hs2))
  · have c1 : ((o1 * s1 - ((Tu D u : ℕ) * (Tu D u' : ℕ) : 𝓞 D.host.E) * (o2 * s2) : 𝓞 D.host.E) : D.host.E) =
        (o1 : D.host.E) * (s1 : D.host.E) - ((Tu D u : ℕ) : D.host.E) * ((Tu D u' : ℕ) : D.host.E) *
          ((o2 : D.host.E) * (s2 : D.host.E)) := by push_cast; ring
    rw [c1, es1, es2, e1, e2]
    rfl
end Formalism.L2.SG.LoopsTies
