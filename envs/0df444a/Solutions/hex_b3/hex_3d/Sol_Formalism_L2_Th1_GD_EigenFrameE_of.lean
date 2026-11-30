-- Prove2me | solution 1 for Formalism.L2.Th1.GD.EigenFrameE_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T04:11:50.256302+00:00
-- url     : https://prove2.me/submissions/2f803647-ee6c-4c98-ab4b-9ac21e9f23c6

import Definitions.hex_6d.hex_b4.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_StatementF
import Definitions.hex_fe.hex_4d.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_FinalA
import Definitions.hex_16.hex_12.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_EigenFrameEOf
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.GD
open Formalism.L2.Th1.H (cmL CmOK matH stdH stdLat blk4 pow4 imgLat relIdx IsIsom)
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
namespace Formalism.L2.Th1.GD
theorem _root_.solution (hF : EigenFrame) (hS : SepPairs) (hN : IntNorm) : EigenFrameE := by
  intro a b c d ha hd lam hlam hcm n _ _ h Λ g hg p _ ι hidx J _ v hv hpd E _ _ _ cE s δ hδ hcδ hsδ hcc hss
    hsc H _ _ emb hinj hembδ hembt hKur act hadj hpres N0 N1 A u hA heig hnorm
  have hp2 : p ≠ 2 := by
    obtain ⟨_, _, h8, _⟩ := hcm
    omega
  refine hF a b c d ha hd lam hlam hcm n h Λ g hg p ι hidx J v hv H N0 N1 A u hA
    {ee : 𝓞 E × 𝓞 E // (ee.2 : E) = cE (ee.1 : E)} (fun ee => act ee.1.1) (fun ee => act ee.1.2)
    (fun ee τ => emb τ (ee.1.1 : E)) (fun ee τ => emb τ (ee.1.2 : E)) ?_ ?_ ?_ ?_ ?_ ?_ hnorm
  · intro ee x y
    exact hadj ee.1.1 ee.1.2 ee.2 x y
  · intro ee
    exact hpres ee.1.2
  · intro ee τ
    exact hN p E (emb τ) ee.1.2
  · intro ee x i
    exact heig ee.1.1 x i
  · intro ee x i
    exact heig ee.1.2 x i
  · intro τ ρ hρ
    obtain ⟨e, he⟩ := hS p hp2 E cE s δ hδ hcδ hsδ hcc hss hsc H emb hinj hembδ hembt hKur τ ρ hρ
    have hint : IsIntegral ℤ (cE (e : E)) := map_isIntegral_int cE (RingOfIntegers.isIntegral_coe e)
    exact ⟨⟨(e, ⟨cE (e : E), hint⟩), rfl⟩, he⟩
end Formalism.L2.Th1.GD
