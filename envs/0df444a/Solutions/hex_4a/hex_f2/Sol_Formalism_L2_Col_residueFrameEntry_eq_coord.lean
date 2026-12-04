-- Prove2me | solution 1 for Formalism.L2.Col.residueFrameEntry_eq_coord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T00:48:53.727544+00:00
-- url     : https://prove2.me/submissions/bf6cf8fb-880f-474b-98a1-97ae5c7d2f17

import Definitions.hex_3b.hex_d1.Def_Formalism_LocalToGlobal_Columns_StdBasisFlagSubmoduleOfBlockTriangular
import Definitions.hex_a4.hex_cc.Def_Formalism_LocalToGlobal_Columns_BlockTriangularMulVecMemPartialFlag
import Theorems.hex_ba.hex_ba.Thm_Formalism_L2_Col_residue_basisVec_eq_single
import Theorems.hex_0e.hex_e4.Thm_Formalism_L2_Col_frameIndex_framePos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
namespace Formalism.L2.Col
theorem _root_.solution {k : Type} [Field k] {k₀ n c : ℕ} (hk : k₀ ≤ n) (κ : (Fin (n + c) → k) ≃ₗ[k] (Fin (n + c) → k)) (l l' : Fin (n + c)) :
    ocbEnt k₀ c n c n κ.toLinearMap (LocE.fPos k₀ c n l.1) (LocE.fPos k₀ c n l'.1) = κ (Pi.single l' 1) l := by
  unfold ocbEnt
  rw [frameIndex_framePos hk l.2, frameIndex_framePos hk l'.2, residue_basisVec_eq_single l'.2]
  unfold Loc.atN
  rw [dif_pos l.2]
  rfl
end Formalism.L2.Col
