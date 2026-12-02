-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.Loss.pb_primes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T10:55:18.182338+00:00
-- url     : https://prove2.me/submissions/6580df1f-f637-4e0a-bfad-af26f9d3ba06

import Definitions.hex_f3.hex_d2.Def_Formalism_LocalToGlobal_GlobalTheory_SuppSat
import Definitions.hex_9e.hex_67.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSaa
import Definitions.hex_ee.hex_dc.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSk
import Definitions.hex_3d.hex_9d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_GenericFramesLetters
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_57.hex_36.Def_Development_AutomorphicArithmetic_OrbitLabellings_EvenAddOrderOfHPOfPowLe
import Definitions.hex_19.hex_0f.Def_Formalism_LocalToGlobal_GlobalTheory_PowFourLtCeilThresholdPrime
import Theorems.hex_ef.hex_9f.Thm_Formalism_L2_GlobalTheoryTheory_Loss_ask_at__ef9f32
import Theorems.hex_61.hex_bb.Thm_Formalism_L2_GlobalTheoryTheory_Loss_pb_ask_zero
import Theorems.hex_99.hex_7d.Thm_Formalism_L2_GlobalTheoryTheory_Loss_pb_toNat_lt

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
open Classical
namespace Formalism.L2.GlobalTheoryTheory.Loss
theorem _root_.solution (H : PtH X K Cr) (j : ℕ) (hj : j ∈ SizeData₂.lifts D) (t : D.host.TT) :
    ∑ p ∈ PsAt L, 2 * Real.log p *
      askAt ((ldAt X K C bo).Iex j (t : D.R.A).val p) ((ldAt X K C bo).at_ (t : D.R.A).val) p
        ((ldAt X K C bo).wz j (t : D.R.A).val p) =
    ∑ p ∈ (LocalQuadraticParts.askPrimes (L.aT t)).filter (fun p => DV.InertK D p), 2 * Real.log p * L.vonMangoldtClassSum j t p := by
  have e1 : ∑ p ∈ PsAt L, 2 * Real.log p *
      askAt ((ldAt X K C bo).Iex j (t : D.R.A).val p) ((ldAt X K C bo).at_ (t : D.R.A).val) p
        ((ldAt X K C bo).wz j (t : D.R.A).val p) = ∑ p ∈ PsAt L, 2 * Real.log p * L.vonMangoldtClassSum j t p := by
    refine Finset.sum_congr rfl (fun p hp => ?_)
    have hp' := (Finset.mem_filter.mp hp).2
    rw [ask_at X K Cr C bo H j hj t p hp'.1 hp'.2]
  rw [e1]
  symm
  apply Finset.sum_subset
  · intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp3, hp4⟩ := Finset.mem_filter.mp hp1
    have := pb_toNat_lt (L := L) t
    have h5 := Finset.mem_range.mp hp3
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp4, hp2⟩
  · intro p hp hn
    have hp' := (Finset.mem_filter.mp hp).2
    have hlt : (L.aT t).toNat < p := by
      by_contra hcon
      exact hn (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp'.1⟩, hp'.2⟩)
    rw [pb_ask_zero j t p hlt, mul_zero]
end Formalism.L2.GlobalTheoryTheory.Loss
