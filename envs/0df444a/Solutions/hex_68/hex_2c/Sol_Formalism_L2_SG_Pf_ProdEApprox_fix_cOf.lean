-- Prove2me | solution 1 for Formalism.L2.SG.Pf.ProdEApprox.fix_cOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T17:14:24.590668+00:00
-- url     : https://prove2.me/submissions/97ad5c78-a446-4416-b50f-89aadf61bd02

import Mathlib
import Definitions.hex_70.hex_67.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ProdEApproxGen
import Definitions.hex_7f.hex_e2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ProdEApproxMono
import Theorems.hex_af.hex_fc.Thm_Formalism_L2_SG_Pf_ProdEApprox_mono_mul
import Theorems.hex_bd.hex_3a.Thm_Formalism_L2_SG_Pf_ProdEApprox_mul_mono
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks



set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.ProdEApprox
variable {A : Type*} [CommRing A] {n : ℕ}
variable {σ : Fin n → Fin n} (hσ : ∀ a, σ (σ a) = a) (ν : Fin n → A)
include hσ
namespace Formalism.L2.SG.Pf.ProdEApprox
theorem _root_.solution (hν : ∀ a, IsUnit (ν a)) (l : Matrix (Fin n) (Fin n) A) :
    l * mono σ ν = mono σ ν * cOf σ ν l := by
  ext i j
  rw [mul_mono hσ, mono_mul]
  simp only [cOf, Matrix.of_apply, hσ]
  rw [← mul_assoc, ← mul_assoc, Ring.mul_inverse_cancel _ (hν i), one_mul]
end Formalism.L2.SG.Pf.ProdEApprox
