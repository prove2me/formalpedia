-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Sig.val_ord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T22:48:13.344817+00:00
-- url     : https://prove2.me/submissions/14c2df53-239b-4328-908d-0b11304375a8

import Definitions.hex_8f.hex_79.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_SignatureIntegrality_UnitaryDoubleCosetIndicator
import Definitions.hex_19.hex_5e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_SignatureIntegrality_LevelTorusLeTorus
import Theorems.hex_b5.hex_05.Thm_UpperTheory_V_Hi_GlAx_val_div_ord
import Theorems.hex_6b.hex_94.Thm_UpperTheory_V_Hi_GlAx_val_zpow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel Matrix GlobalTheory.SmGL GlobalTheory.SplitWeil UpperTheory.V.Hi UpperTheory.V.AlgebraTools
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Sig
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
namespace UpperTheory.V.Z.Sym.Sig
theorem _root_.solution (x : kˣ) : valuation k (x : k) = uniformizer k ^ ord k x := by
  have h := GlAx.val_div_ord x
  rw [Units.val_div_eq_div_val, map_div₀, GlAx.val_zpow] at h
  exact (div_eq_one_iff_eq (zpow_pos GlAx.unif_pos _).ne').1 h
end UpperTheory.V.Z.Sym.Sig
