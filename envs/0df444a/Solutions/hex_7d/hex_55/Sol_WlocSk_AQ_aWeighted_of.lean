-- Prove2me | solution 1 for WlocSk.AQ.aWeighted_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:36:13.92915+00:00
-- url     : https://prove2.me/submissions/df2301f1-adae-4d7c-b75d-c93e0199dccf

import Definitions.hex_1b.hex_c0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_StarOfInv
import Definitions.hex_56.hex_91.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_WavePacketL1L2OfHypotheses
import Theorems.hex_9d.hex_d4.Thm_WlocSk_AQ_opn_nonneg
import Theorems.hex_bc.hex_90.Thm_WlocSk_AQ_nilradical_half_sum_nonneg
import Theorems.hex_eb.hex_8c.Thm_WlocSk_AQ_facts
import Theorems.hex_6b.hex_81.Thm_WlocSk_AQ_G_int
import Theorems.hex_6b.hex_64.Thm_WlocSk_AQ_nu_bound
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.MainNotions.S Formalism.MainNotions.CayleySignature Formalism.L2.SG.SplitPrimeNormLemmas Formalism.L2.SG.WuDecay
open scoped InnerProductSpace ENNReal Classical
open WlocSk
open WlocSk.AQ
variable {k r : ℕ}
attribute [local instance] WlocSk.AQ.instAlgCLM
attribute [local instance] WlocSk.AQ.instModCLM
variable {z : Fin (2 * r + k + 1) → ℂ} {c : Fin r → ℂ} {u : Fin k → ℝ} {v : Fin (k - 1) → ℝ}
  {b : Fin (2 * r + 2) → ℝ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {σ : Mat k r → (H →L[ℂ] H)} {Vp : Type} [NormedAddCommGroup Vp] [InnerProductSpace ℂ Vp]
  [FiniteDimensional ℂ Vp] {π : Mat k r → (Vp →L[ℂ] Vp)} {w : H}
  {μG μS ν μW μN : Measure (Formalism.QuantumDeterminants.Mt k r)}
namespace WlocSk.AQ
theorem _root_.solution (hSG : SGrp) (hPU : PiUnit) (hSig : SigmaG) (hSP : SProd) (hDec : Decay) :
    AWeighted := by
  intro k r z c u v b H _ _ _ σ Vp _ _ _ π w μG μS ν μW μN hyp _ hCW x₀ hx₀ ξ
  have hσ := (facts hSG hPU hSig hyp).1
  refine nu_bound hSG hPU hSig hSP hyp x₀ ξ (N1H k r) nilradical_half_sum_nonneg (G_int hDec hCW hσ hyp hx₀)
    (fun x => nuH k r z (Matrix.of x) ^ N1H k r) ?_
  intro x _ s hs
  have hbdd : BddBelow (Set.range fun t : Formalism.QuantumDeterminants.Sset k r z => opn ((t : Mat k r) * Matrix.of x)) :=
    ⟨0, by rintro _ ⟨t, rfl⟩; exact opn_nonneg _⟩
  have h1 : nuH k r z (Matrix.of x) ≤ opn (s * Matrix.of x) :=
    ciInf_le hbdd (⟨s, hs⟩ : Formalism.QuantumDeterminants.Sset k r z)
  have h0 : 0 ≤ nuH k r z (Matrix.of x) := Real.iInf_nonneg (fun t => opn_nonneg _)
  exact Real.rpow_le_rpow h0 h1 nilradical_half_sum_nonneg
end WlocSk.AQ
