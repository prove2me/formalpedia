-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Mass.SumDev.mem_prod_asIdeal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-24T12:51:16.854821+00:00
-- url     : https://prove2.me/submissions/58856db5-0a99-48de-b6e3-cb591e8affbe

import Mathlib
import Definitions.hex_c5.hex_21.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TruncSum
import Definitions.hex_61.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EulerProductConvergenceBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.Mass.MeanV PositivityTheory.Rg.Mass NumberField IsDedekindDomain MeasureTheory Topology Filter
open scoped ENNReal NNReal Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Mass GlobalTheory.CompanionTheory.Mass.SumDev
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.CompanionTheory.Mass.SumDev
theorem _root_.solution (t : Finset (HeightOneSpectrum (𝓞 F))) {y : 𝓞 F} (h : ∀ v ∈ t, y ∈ v.asIdeal) :
    y ∈ ∏ v ∈ t, v.asIdeal := by
  revert h
  refine Finset.induction_on t (fun _ => by simp) ?_
  intro v t hv ih h
  rw [Finset.prod_insert hv]
  have hcop : IsCoprime v.asIdeal (∏ w ∈ t, w.asIdeal) := by
    refine IsCoprime.prod_right fun w hw => ?_
    rw [Ideal.isCoprime_iff_sup_eq]
    refine Ideal.IsMaximal.coprime_of_ne v.isMaximal w.isMaximal fun hvw => hv ?_
    rw [HeightOneSpectrum.ext hvw]
    exact hw
  rw [Ideal.mul_eq_inf_of_isCoprime hcop]
  exact Ideal.mem_inf.mpr ⟨h v (Finset.mem_insert_self v t), ih fun w hw => h w (Finset.mem_insert_of_mem hw)⟩
end GlobalTheory.CompanionTheory.Mass.SumDev
