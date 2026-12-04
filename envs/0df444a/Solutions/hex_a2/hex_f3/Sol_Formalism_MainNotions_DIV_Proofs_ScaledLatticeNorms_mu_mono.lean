-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Proofs.ScaledLatticeNorms.mu_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T22:43:03.353666+00:00
-- url     : https://prove2.me/submissions/a17f4e0c-33e1-4738-bfb7-e5a996b8f526

import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_4e.hex_2e.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_ClosedPartStatementHolds
import Definitions.hex_03.hex_d0.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_FamilyStatementOfScaledLemmas
import Theorems.hex_c3.hex_98.Thm_Formalism_HN_plLat
import Theorems.hex_16.hex_22.Thm_Formalism_HN_sizeMu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.PrimeDegreeVariant
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Proofs Formalism.MainNotions.DIV.Proofs.ScaledLatticeNorms
variable {K : Type} [Field K] [NumberField K] [StarRing K] [NumberField.IsTotallyComplex K]
  {V ι : Type} [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
  [Fintype ι] [DecidableEq ι]
  {W κ : Type} [AddCommGroup W] [Module K W] [Module (𝓞 K) W] [IsScalarTower (𝓞 K) K W]
  [Fintype κ] [DecidableEq κ]
namespace Formalism.MainNotions.DIV.Proofs.ScaledLatticeNorms
theorem _root_.solution (b : Basis ι K V) (X : InfinitePlace K → Matrix ι ι ℂ) (hX : ∀ v, IsUnit (X v).det)
    {M N : Submodule (𝓞 K) V} (hMN : M ≤ N) (hM : M.FG) (hN : N.FG) (hM0 : M ≠ ⊥)
    (hrk : Formalism.HN.rkK N = Formalism.HN.rkK M) :
    Formalism.HN.muDef b X M ≤ Formalism.HN.muDef b X N := by
  have hN0 : N ≠ ⊥ := fun h => hM0 (eq_bot_iff.2 (h ▸ hMN))
  obtain ⟨-, hmM, -, -, -, hle⟩ := Formalism.HN.sizeMu K V ι b X hX M hM hM0
  obtain ⟨-, hmN, -, -, -, -⟩ := Formalism.HN.sizeMu K V ι b X hX N hN hN0
  have hhtN := (Formalism.HN.plLat K V ι b X hX N hN).2.2
  have hhtM := (Formalism.HN.plLat K V ι b X hX M hM).2.2
  have h := hle N hMN hN hrk
  rw [hmM, hmN]
  unfold Formalism.HN.size
  rw [hrk, Real.log_rpow hhtN, Real.log_rpow hhtM]
  have hl : Real.log (Formalism.HN.ht b X N) ≤ Real.log (Formalism.HN.ht b X M) := Real.log_le_log hhtN h
  have hp : 0 ≤ (1 : ℝ) / (2 * (Formalism.HN.nPl K : ℝ) * (Formalism.HN.rkK M : ℝ)) := by positivity
  nlinarith
end Formalism.MainNotions.DIV.Proofs.ScaledLatticeNorms
