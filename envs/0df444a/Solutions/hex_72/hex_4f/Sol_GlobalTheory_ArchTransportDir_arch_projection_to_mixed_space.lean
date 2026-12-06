-- Prove2me | solution 1 for GlobalTheory.ArchTransportDir.arch_projection_to_mixed_space
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:38:53.843687+00:00
-- url     : https://prove2.me/submissions/7db85036-eee9-41f3-9933-1570d3aca980

import Mathlib
import Definitions.hex_24.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransportF
import Definitions.hex_24.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdeleJoinZero
import Definitions.hex_10.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationDarbouxCoordinates
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
noncomputable section
open GlobalTheory GlobalTheory.ArchTransportDir
variable (F : Type) [Field F] [NumberField F]
variable {F} {κ : Type} [Fintype κ]
local notation "toM" => InfiniteAdeleRing.ringEquiv_mixedSpace F
namespace GlobalTheory.ArchTransportDir
theorem _root_.solution {a : AF F} (ha : eInf F * a = a) : GlobalTheory.WeilL2Words.arch1 F (toM a.1) = a := by
  have h2 : a.2 = 0 := by
    rw [← ha]
    show (0 : FiniteAdeleRing (𝓞 F) F) * a.2 = 0
    exact zero_mul _
  show (((toM).symm (toM a.1), 0) : AF F) = a
  rw [RingEquiv.symm_apply_apply]
  show ((a.1, 0) : InfiniteAdeleRing F × FiniteAdeleRing (𝓞 F) F) = a
  exact Prod.ext rfl h2.symm
end GlobalTheory.ArchTransportDir
