-- Prove2me | solution 1 for Formalism.CohomologicalDescent.RealLocalDeltaNabla.tensor_instance_three
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T16:00:44.903589+00:00
-- url     : https://prove2.me/submissions/e4660fd4-5087-4151-aeaf-59465b06606f

import Definitions.hex_18.hex_af.Def_Formalism_PieriBlockIdeals_LocalFaithfullyFlat
import Definitions.hex_4e.hex_01.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_SL2BinomialLattices
import Definitions.hex_0f.hex_51.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_ExactExponentLatticeIncl
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_46.hex_19.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_RealLocalDeltaNabla
import Theorems.hex_d0.hex_7d.Thm_Formalism_CohomologicalDescent_RealLocalDeltaNabla_least_exponent_over_ring
import Theorems.hex_da.hex_ca.Thm_Formalism_CohomologicalDescent_RealLocalDeltaNabla_tensor_real_bound
import Theorems.hex_9a.hex_24.Thm_Formalism_CohomologicalDescent_RealLocalDeltaNabla_maxVal_three_three
import Theorems.hex_7f.hex_cd.Thm_Formalism_CohomologicalDescent_LA_exact_z_rank_two_one_column
import Theorems.hex_e4.hex_5c.Thm_Formalism_CohomologicalDescent_LA_la_eExp_r2n1
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply



set_option autoImplicit false
open MvPolynomial TensorProduct
noncomputable section
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.RealLocalDeltaNabla
open Formalism.GradedWeylDivisibility Formalism.UG Formalism.RankGapBounds.JumpSetsAlt Formalism.RankGapBounds.FormsTensorLocalization Formalism.CohomologicalDescent.LA Formalism.CohomologicalDescent.SL2BinomialLattices
namespace Formalism.CohomologicalDescent.RealLocalDeltaNabla
theorem _root_.solution : Instance3 := by
  have hp : Nat.Prime 3 := Nat.prime_three
  have hu : ¬ IsUnit ((3 : ℕ) : ℤ_[3]) := PadicInt.p_nonunit
  have he : eExp (lamU 2 1 (fun _ => 3)) 3 = 1 := by rw [la_eExp_r2n1, maxVal_three_three]
  have hx : exZ 2 1 (by norm_num) (fun _ => 3) 3 = 1 := by rw [exact_z_rank_two_one_column _ _ 3 hp, he]
  have ha : Antitone (fun _ : Fin 1 => 3) := antitone_const
  refine ⟨hx, he, ?_, ?_, ?_⟩
  · by_contra hcon
    push Not at hcon
    have h0 := (least_exponent_over_ring ℤ_[3] 3 hp hu 2 1 (by norm_num) (fun _ => 3) ha 0).1
      (fun x => by
        rw [pow_zero, one_smul]
        exact hcon x.1 x.2)
    omega
  · intro x hx'
    have h1 := (least_exponent_over_ring ℤ_[3] 3 hp hu 2 1 (by norm_num) (fun _ => 3) ha 1).2 hx.le ⟨x, hx'⟩
    have h2 : ((3 : ℕ) : ℤ_[3]) ^ 1 • x ∈ weyl ℤ_[3] 2 1 (by norm_num) (fun _ => 3) := h1
    simpa using h2
  · intro y
    have h := tensor_real_bound ℤ_[3] 3 hp hu (Fin 2) (fun _ => 2) (fun _ => 1)
      (fun _ => by norm_num) (fun _ _ => 3) (fun _ => ha) y
    have hs : exSum (ι := Fin 2) (fun _ => 2) (fun _ => 1) (fun _ => by norm_num) (fun _ _ => 3) 3
        = 2 := by
      unfold exSum
      simp [hx]
    rw [hs] at h
    simpa using h
end Formalism.CohomologicalDescent.RealLocalDeltaNabla
