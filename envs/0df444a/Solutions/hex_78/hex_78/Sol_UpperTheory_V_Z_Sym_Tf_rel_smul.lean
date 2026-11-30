-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Tf.rel_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T18:11:53.876321+00:00
-- url     : https://prove2.me/submissions/e089a465-afd6-41c6-993c-33799db86e77

import Definitions.hex_5b.hex_1c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_TraceFormulaEigenvalues_IsGenEig
import Definitions.hex_24.hex_76.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_TraceFormulaEigenvalues_TraceBlocks

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MulAction
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Tf
variable {Γ Y V : Type} [Group Γ] [MulAction Γ Y] [AddCommGroup V] [Module ℂ V]
namespace UpperTheory.V.Z.Sym.Tf
theorem _root_.solution (Γ₀ : Subgroup Γ) [Γ₀.Normal] (g : Γ) (y : Y) :
    Γ₀.relIndex (stabilizer Γ (g • y)) = Γ₀.relIndex (stabilizer Γ y) := by
  rw [stabilizer_smul_eq_stabilizer_map_conj]
  conv_lhs => rw [← Subgroup.Normal.map_conj_eq Γ₀ g]
  exact Subgroup.relIndex_map_map_of_injective _ _ (MulAut.conj g).injective
end UpperTheory.V.Z.Sym.Tf
