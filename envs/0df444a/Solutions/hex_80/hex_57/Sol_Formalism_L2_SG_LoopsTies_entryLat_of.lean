-- Prove2me | solution 1 for Formalism.L2.SG.LoopsTies.entryLat_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T01:39:10.401717+00:00
-- url     : https://prove2.me/submissions/5889e4d7-23d9-45a5-8a01-aa3d6ada34d3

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
import Theorems.hex_69.hex_e0.Thm_Formalism_L2_SG_LoopsTies_one_le_prod_phi
import Theorems.hex_8e.hex_14.Thm_Formalism_L2_SG_LoopsTies_zhatL_mem
import Theorems.hex_bd.hex_fc.Thm_Formalism_L2_SG_LoopsTies_zequiv_mem
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_f4.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_zero
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_76.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_zero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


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
theorem _root_.solution (T : TermTie D) {u u' : D.what₂.Word}
    (hX : ∀ t : D.s.Term u u', XLam (T.abelian₂ t) (T.fl t) = XS D (T.fl t).fl ∧
      XLam (T.abelian₂ t) (T.fl' t) = XS D (T.fl' t).fl) :
    BridgeLemma₂.wordPairEntriesInLattice T u u' := by
  intro a b
  refine ⟨latAB a b, ?_, ?_⟩
  · intro x hx hx0
    obtain ⟨y, hy, rfl⟩ := AddSubgroup.mem_map.1 hx
    obtain ⟨o, ho, rfl⟩ := AddSubgroup.mem_map.1 hy
    have h0 : ((o : 𝓞 D.host.E) : D.host.E) ≠ 0 := by
      intro h
      apply hx0
      show phiAB a b ((algebraMap (𝓞 D.host.E) D.host.E) o) = 0
      rw [show (algebraMap (𝓞 D.host.E) D.host.E) o = ((o : 𝓞 D.host.E) : D.host.E) from rfl, h, map_zero]
    exact one_le_prod_phi a b o ho h0
  · intro t Z _ _ hZ
    obtain ⟨o, ho, e⟩ := zequiv_mem hZ (fun c d => zhatL_mem T t (hX t).1 (hX t).2 c d) a b
    refine AddSubgroup.mem_map.2 ⟨(o : D.host.E), AddSubgroup.mem_map.2 ⟨o, ho, rfl⟩, ?_⟩
    funext τ
    show ((rhoF D a * rhoF D b : ℝ) : ℂ) * embS D τ (o : D.host.E) = _
    rw [e]
end Formalism.L2.SG.LoopsTies
