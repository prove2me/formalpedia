-- Prove2me | solution 1 for Formalism.L2.SG.Pf.ProdEApprox.fix_pat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:46:39.756752+00:00
-- url     : https://prove2.me/submissions/ee271655-7198-4fdd-be8e-05b70ab4594d

import Mathlib
import Definitions.hex_70.hex_67.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ProdEApproxGen
import Definitions.hex_7f.hex_e2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ProdEApproxMono
import Theorems.hex_9f.hex_d8.Thm_Formalism_L2_SG_Pf_ProdEApprox_fix_entry

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.ProdEApprox
variable {A : Type*} [CommRing A] {n : ℕ}
variable {σ : Fin n → Fin n} (hσ : ∀ a, σ (σ a) = a) (ν : Fin n → A)
include hσ
namespace Formalism.L2.SG.Pf.ProdEApprox
theorem _root_.solution (hν : ∀ a, IsUnit (ν a)) {l c : Matrix (Fin n) (Fin n) A} (hc : ∀ i j, j < i → c i j = 0)
    (h : l * mono σ ν = mono σ ν * c) (i j : Fin n) (hij : σ j < σ i) : l i j = 0 := by
  have e := fix_entry hσ ν h i j
  rw [hc _ _ hij, mul_zero] at e
  exact (hν j).mul_left_eq_zero.mp e
end Formalism.L2.SG.Pf.ProdEApprox
