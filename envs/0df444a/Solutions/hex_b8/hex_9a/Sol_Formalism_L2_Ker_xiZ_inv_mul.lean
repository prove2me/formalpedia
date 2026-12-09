-- Prove2me | solution 1 for Formalism.L2.Ker.xiZ_inv_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-09T20:37:46.552632+00:00
-- url     : https://prove2.me/submissions/137ae217-3206-45a7-a43e-fdf8c5de7ba4

import Mathlib
import Definitions.hex_1a.hex_8e.Def_Formalism_LocalToGlobal_KernelLattices_KerHypAll
import Definitions.hex_f5.hex_f3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_TopLawQ
import Definitions.hex_f1.hex_a1.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_KerEquivConcrete
import Definitions.hex_c2.hex_33.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_RatKDeg
import Definitions.hex_9f.hex_ff.Def_Formalism_LocalToGlobal_Columns_ChainLawXiF
import Definitions.hex_11.hex_13.Def_Formalism_LocalToGlobal_Columns_ChainLawPsi
import Definitions.hex_71.hex_25.Def_Formalism_LocalToGlobal_Columns_ChainLawTw
import Definitions.hex_17.hex_67.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_KerHypAll
import Theorems.hex_5b.hex_1a.Thm_Formalism_L2_Ker_xiZ_unit


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
namespace Formalism.L2.Ker
theorem _root_.solution {k K : Type} [CommRing k] [Field K] (ξ : kˣ →* Kˣ) {a : k} (ha : IsUnit a) : xiZ ξ⁻¹ a * xiZ ξ a = 1 := by
  obtain ⟨u, rfl⟩ := ha
  rw [xiZ_unit, xiZ_unit, MonoidHom.inv_apply, ← Units.val_mul, inv_mul_cancel, Units.val_one]
end Formalism.L2.Ker
