-- Prove2me | solution 1 for Formalism.L2.Col.ChainCounts.intAt_zpow_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T11:16:04.629075+00:00
-- url     : https://prove2.me/submissions/011fadd8-2d11-47a4-b739-72b67394ed21

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_af.hex_b8.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_ChainCounts
import Theorems.hex_c2.hex_07.Thm_Formalism_L2_Col_ChainCounts_intAt_natCast
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul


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
open Formalism.L2.Col.ChainCounts
variable {E : Type} [Field E] [NumberField E]
namespace Formalism.L2.Col.ChainCounts
theorem _root_.solution (P : HeightOneSpectrum (𝓞 E)) {k : ℤ} (hk : 0 ≤ k) {a : E} (ha : IntAt P a) :
    IntAt P ((qOf P : E) ^ k * a) := by
  obtain ⟨k', rfl⟩ := Int.eq_ofNat_of_zero_le hk
  rw [zpow_natCast]
  have h := intAt_natCast (E := E) P (qOf P ^ k')
  push_cast at h
  exact IntAt.mul h ha
end Formalism.L2.Col.ChainCounts
