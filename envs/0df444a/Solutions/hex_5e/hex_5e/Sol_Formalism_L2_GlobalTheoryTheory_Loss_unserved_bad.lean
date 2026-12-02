-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.Loss.unserved_bad
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T11:15:56.045502+00:00
-- url     : https://prove2.me/submissions/dabe8a61-dfcf-4fef-9829-86836359ecc3

import Definitions.hex_f3.hex_d2.Def_Formalism_LocalToGlobal_GlobalTheory_SuppSat
import Definitions.hex_9e.hex_67.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSaa
import Definitions.hex_ee.hex_dc.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSk
import Definitions.hex_3d.hex_9d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_GenericFramesLetters
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_57.hex_36.Def_Development_AutomorphicArithmetic_OrbitLabellings_EvenAddOrderOfHPOfPowLe
import Definitions.hex_19.hex_0f.Def_Formalism_LocalToGlobal_GlobalTheory_PowFourLtCeilThresholdPrime
import Theorems.hex_60.hex_de.Thm_Formalism_L2_GlobalTheoryTheory_Loss_pc_mem_Ps
import Theorems.hex_b7.hex_48.Thm_Formalism_L2_GlobalTheoryTheory_Loss_pc_served_iff
import Theorems.hex_d7.hex_4a.Thm_Formalism_L2_GlobalTheoryTheory_Loss_pc_drop_iff
import Theorems.hex_d2.hex_bf.Thm_Formalism_L2_GlobalTheoryTheory_Loss_pc_cand
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Loss
open Formalism.BasicNotions Formalism.MainNotions Formalism.LFunctionChainParameters.DeficitSplitLemmas Formalism.LFunctionChainParameters.PrimeWindowSizeBounds
variable {D : D7} {L : SizeData₂ D} (X : G.Inst D L) (K : G.Consts) (Cr C bo : ℝ)
variable {X K Cr}
variable (X K Cr)
namespace Formalism.L2.GlobalTheoryTheory.Loss
theorem _root_.solution (H : PtH X K Cr) (hT : ∀ u, ¬ InertK D (D.mem u).A.T) (p : ℕ) (hp : p ∈ PsAt L)
    (h : clAt X K p = PClass.served) (n : ℕ)
    (hn : n ∈ TTv D \ (ldAt X K C bo).TTp p) : p ∈ largeOrderResiduePrimes L ∧ badAt X p n := by
  classical
  obtain ⟨-, hpp, hI⟩ := pc_mem_Ps.1 hp
  have hnd : ¬ NoGain X K Cr p := by
    rw [← pc_drop_iff H hT hp]
    exact (pc_served_iff X K p).1 h
  obtain ⟨hn1, hn2⟩ := Finset.mem_sdiff.1 hn
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hn1
  have ht2 : t ∉ G.TTP X K (G.aL L) (G.bL L) p := fun hh => hn2 (Finset.mem_image_of_mem _ hh)
  have hcase : ¬ (G.IsSg D p ∨ L.sc.X' ≤ (p : ℝ)) := by
    intro hh
    apply ht2
    unfold G.TTP
    rw [if_pos hh]
    exact ht
  have hc0 : G.IsResidueClassZero D p := by
    rcases hI with hs | hc
    · exact absurd (Or.inl hs) hcase
    · exact hc
  have hpX : (p : ℝ) < L.sc.X' := not_le.1 (fun hh => hcase (Or.inr hh))
  obtain ⟨hc, hs⟩ := pc_cand X K Cr H.Knn H.Cr1 p hpp hc0 hpX hnd
  have hVV : G.VV X K (G.aL L) (G.bL L) p = G.goodReps X p := by
    unfold G.VV
    rw [if_pos ⟨hc, hs⟩]
  have ht3 : X.bs (G.stepP D p) t ∉ G.goodReps X p := by
    intro hh
    apply ht2
    unfold G.TTP
    rw [if_neg hcase, Finset.mem_filter, hVV]
    exact ⟨ht, hh⟩
  refine ⟨?_, ?_⟩
  · unfold largeOrderResiduePrimes
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_ceil.2 hpX, hpp, hc0, hc.2.2.2.1⟩
  · unfold badAt
    rw [D.R.toFrame.ofNat_val]
    intro hg
    apply ht3
    unfold G.goodReps G.reps
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), hg⟩
end Formalism.L2.GlobalTheoryTheory.Loss
