-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Sig.kc_sep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T22:26:20.978478+00:00
-- url     : https://prove2.me/submissions/4788f520-2ea5-4e85-af8d-138e033e3aa1

import Definitions.hex_19.hex_5e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_SignatureIntegrality_LevelTorusLeTorus
import Definitions.hex_7a.hex_a2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_SignatureIntegrality_HodgeTateFromSandwich
import Definitions.hex_08.hex_ee.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_SignatureIntegrality_SignatureTorusFixedPoints_IsOpenKc
import Theorems.hex_04.hex_70.Thm_UpperTheory_V_Hi_GlAx_mem_Kc
import Theorems.hex_a5.hex_bf.Thm_UpperTheory_V_Z_Sym_Sig_val_ord


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel Matrix Polynomial GlobalTheory.SmGL GlobalTheory.SplitWeil UpperTheory.V.Hi UpperTheory.V.AlgebraTools UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Sig UpperTheory.V.Z.Sym.Loc UpperTheory.V.Z.Sym.Glob
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
namespace UpperTheory.V.Z.Sym.Sig
theorem _root_.solution {g : GL (Fin n) k} (h : ∀ m, g ∈ Kc k n m) : g = 1 := by
  refine Units.ext (sub_eq_zero.1 (Matrix.ext fun i j => ?_))
  by_contra h0
  have := (GlAx.mem_Kc.1 (h ((ord k (Units.mk0 _ h0)).natAbs + 1))).1 i j
  rw [show (g.val - 1) i j = (Units.mk0 _ h0 : kˣ) from rfl, val_ord,
    zpow_le_zpow_iff_right_of_lt_one₀ GlAx.unif_pos uniformizer_lt_one] at this
  omega
end UpperTheory.V.Z.Sym.Sig
