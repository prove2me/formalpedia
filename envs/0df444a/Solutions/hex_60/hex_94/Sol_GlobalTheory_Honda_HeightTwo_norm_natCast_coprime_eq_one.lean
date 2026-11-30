-- Prove2me | solution 1 for GlobalTheory.Honda.HeightTwo.norm_natCast_coprime_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T08:31:04.215802+00:00
-- url     : https://prove2.me/submissions/7f4edd92-1294-4f3c-ab95-66257f930cb3

import Definitions.hex_71.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EndOmega
import Definitions.hex_0e.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeightTwoHondaTypeFirstCoeffNormEqOne
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.Honda
noncomputable section
open GlobalTheory GlobalTheory.Honda GlobalTheory.Honda.HeightTwo
variable {K : Type} [NormedField K] [IsUltrametricDist K]
namespace GlobalTheory.Honda.HeightTwo
theorem _root_.solution (l u : ℕ) (hp : l.Prime) (hl1 : ‖(l : K)‖ < 1) (hu : ¬ l ∣ u) :
    ‖(u : K)‖ = 1 := by
  have hcop : Nat.Coprime u l := Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).mpr hu)
  refine le_antisymm (IsUltrametricDist.norm_natCast_le_one K u) (not_lt.mp fun h => ?_)
  have hb := Nat.gcd_eq_gcd_ab u l
  rw [hcop.gcd_eq_one] at hb
  have hK := congrArg (fun z : ℤ => (z : K)) hb
  push_cast at hK
  have h1 : ‖(u : K) * (Nat.gcdA u l : K)‖ < 1 := by
    rw [norm_mul]
    calc ‖(u : K)‖ * ‖(Nat.gcdA u l : K)‖ ≤ ‖(u : K)‖ * 1 :=
          mul_le_mul_of_nonneg_left (IsUltrametricDist.norm_intCast_le_one K _) (norm_nonneg _)
      _ < 1 := by simpa using h
  have h2 : ‖(l : K) * (Nat.gcdB u l : K)‖ < 1 := by
    rw [norm_mul]
    calc ‖(l : K)‖ * ‖(Nat.gcdB u l : K)‖ ≤ ‖(l : K)‖ * 1 :=
          mul_le_mul_of_nonneg_left (IsUltrametricDist.norm_intCast_le_one K _) (norm_nonneg _)
      _ < 1 := by simpa using hl1
  have h3 := IsUltrametricDist.norm_add_le_max ((u : K) * (Nat.gcdA u l : K)) ((l : K) * (Nat.gcdB u l : K))
  rw [← hK, norm_one] at h3
  exact absurd h3 (not_le.mpr (max_lt h1 h2))
end GlobalTheory.Honda.HeightTwo
