-- Prove2me | solution 1 for Formalism.L2.Col.recDGamC_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-08T01:05:11.131488+00:00
-- url     : https://prove2.me/submissions/b0dd407c-6c9d-4111-98b4-ad2c147df144

import Definitions.hex_08.hex_6a.Def_Formalism_LocalToGlobal_Columns_RecChainUnfOne
import Definitions.hex_6a.hex_e2.Def_Formalism_LocalToGlobal_Columns_DGamAut
import Definitions.hex_d8.hex_ff.Def_Formalism_LocalToGlobal_Columns_RecChainCUnfPol
import Theorems.hex_44.hex_a8.Thm_Formalism_L2_Col_famLcm_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix MvPolynomial
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Forms Formalism.L2.Ker
attribute [instance] LevCh.finβ LevCh.decβ
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Λ : LevCh X Pr R)
namespace Formalism.L2.Col
theorem _root_.solution (hX : X.Ok) : 0 < recDGamC W Λ hX := by
  classical
  refine Nat.pos_of_ne_zero ?_
  unfold recDGamC
  rw [Ne, Finset.lcm_eq_zero_iff]
  rintro ⟨u, -, h⟩
  rw [Finset.lcm_eq_zero_iff] at h
  obtain ⟨j, -, h⟩ := h
  exact (famLcm_pos _ _).ne' h
end Formalism.L2.Col
