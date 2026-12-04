-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Eq.Sq.psiT_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T00:21:16.947301+00:00
-- url     : https://prove2.me/submissions/48d822be-6afd-4205-be81-e7ec2e11841c

import Definitions.hex_35.hex_e4.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_SplitTripleEquations_MuOneOfSplit
import Definitions.hex_1c.hex_bf.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_RightMoveTrianglesOfUnit
import Definitions.hex_2a.hex_c5.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_SplitTripleEquations_SplitTriOf
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Classical
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds.Eq.Sq
open Formalism.MainNotions Formalism.L2.Th1.H Formalism.L2.PairingIndexBounds.Eq
variable {V : Type} [AddCommGroup V] [Module ℂ V]
namespace Formalism.L2.PairingIndexBounds.Eq.Sq
theorem _root_.solution {H : Sesq V} {α : V → ℂ} {Λ₂ Λ₃ : AddSubgroup V} (h2 : IsSemiChar H Λ₂ α) (h3 : IsSemiChar H Λ₃ α)
    {z y : V} (hz : z ∈ Λ₃) (hy : y ∈ Λ₂)
    (hlaw : α (z + y) = α z * α y * Complex.exp ((Real.pi : ℂ) * Complex.I * (altE H z y : ℂ))) :
    psiT H α z y = 1 := by
  have hz2 : α z * α z = 1 := by rcases h3.1 z hz with h | h <;> rw [h] <;> norm_num
  have hy2 : α y * α y = 1 := by rcases h2.1 y hy with h | h <;> rw [h] <;> norm_num
  have he : Complex.exp ((Real.pi : ℂ) * Complex.I * (altE H z y : ℂ)) *
      Complex.exp (-(Real.pi : ℂ) * Complex.I * (altE H z y : ℂ)) = 1 := by
    rw [← Complex.exp_add, show (Real.pi : ℂ) * Complex.I * (altE H z y : ℂ) +
      -(Real.pi : ℂ) * Complex.I * (altE H z y : ℂ) = 0 by ring, Complex.exp_zero]
  unfold psiT
  rw [hlaw]
  calc _ = (α z * α z) * (α y * α y) * (Complex.exp ((Real.pi : ℂ) * Complex.I * (altE H z y : ℂ)) *
      Complex.exp (-(Real.pi : ℂ) * Complex.I * (altE H z y : ℂ))) := by ring
    _ = 1 := by rw [hz2, hy2, he]; ring
end Formalism.L2.PairingIndexBounds.Eq.Sq
