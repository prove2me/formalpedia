-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuOne_flagInt_unit_eq_41f9f1b2110c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T02:27:27.186835+00:00
-- url     : https://prove2.me/submissions/01d53d26-3602-4b65-9647-3c23ec23e168

import Mathlib
import Definitions.hex_a1.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_PermFinTwoUniv
import Definitions.hex_50.hex_ec.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagIntMuOneDet
import Definitions.hex_61.hex_10.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagIntMuOneCoeff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open GroundTheory.Heights₂.Heights.LowerBoundFree.FlagIntMuOne
open MvPolynomial Finset
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.FlagIntMuOne
theorem _root_.solution (N : ℕ) (P : RootPoly Unit N) :
    flagInt Unit N P =
      ∑ σ : Equiv.Perm (Fin N), ((Equiv.Perm.sign σ : ℤ) : ℚ) * coeff (rhoPerm N σ) P := by
  unfold flagInt antisym
  rw [coeff_sum, ← (Equiv.funUnique Unit (Equiv.Perm (Fin N))).symm.sum_comp]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [coeff_smul, smul_eq_mul]
  congr 1
  · simp [weylSign]
  · have hinj : Function.Injective (weylAct Unit N ((Equiv.funUnique Unit _).symm σ)) := by
      rintro ⟨⟨⟩, a⟩ ⟨⟨⟩, b⟩ h
      simpa [weylAct] using h
    have hρ : rhoMono Unit N =
        Finsupp.mapDomain (weylAct Unit N ((Equiv.funUnique Unit _).symm σ)) (rhoPerm N σ) := by
      ext ⟨⟨⟩, k⟩
      obtain ⟨i, rfl⟩ := σ.surjective k
      have : ((), σ i) = weylAct Unit N ((Equiv.funUnique Unit _).symm σ) ((), i) := rfl
      rw [this, Finsupp.mapDomain_apply hinj]
      simp [rhoMono, rhoPerm, weylAct]
    rw [hρ, coeff_rename_mapDomain _ hinj]
end GroundTheory.Heights₂.Heights.LowerBoundFree.FlagIntMuOne
