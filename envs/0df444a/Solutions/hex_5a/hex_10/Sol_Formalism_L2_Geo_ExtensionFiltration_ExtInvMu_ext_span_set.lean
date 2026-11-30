-- Prove2me | solution 1 for Formalism.L2.Geo.ExtensionFiltration.ExtInvMu.ext_span_set
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:28:56.756995+00:00
-- url     : https://prove2.me/submissions/be81512b-0c77-499f-83b1-4c9ba92433eb

import Definitions.hex_f4.hex_12.Def_Formalism_LocalToGlobal_LatticeGeometry_OperatorNormFibers_StExtInv
import Definitions.hex_5b.hex_de.Def_Formalism_LocalToGlobal_LatticeGeometry_OperatorNormFibers_PExtInvMuA
import Theorems.hex_fe.hex_e7.Thm_Formalism_L2_Geo_ExtensionFiltration_ExtInvMu_base_change_emb_smul
import Theorems.hex_72.hex_51.Thm_Formalism_L2_Geo_ExtensionFiltration_ExtInvMu_root_of_unity_character_add
import Theorems.hex_0e.hex_ac.Thm_Formalism_L2_Geo_ExtensionFiltration_ExtInvMu_base_change_emb_zero
import Theorems.hex_39.hex_eb.Thm_Formalism_L2_Geo_ExtensionFiltration_ExtInvMu_ext_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Geo Formalism.L2.Geo.ExtensionFiltration Formalism.L2.Geo.ExtensionFiltration.ExtInvMu
open Formalism.BasicNotions Formalism.HN Formalism.HermitianLatticesTheory Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.L2.Geo.ExtensionFiltration.ExtInvSk
variable {K : Type} [Field K] [NumberField K] [StarRing K]
  (K' : Type) [Field K'] [NumberField K'] [StarRing K'] [Algebra K K']
namespace Formalism.L2.Geo.ExtensionFiltration.ExtInvMu
theorem _root_.solution (A : HLat K) (S : Set A.V) :
    ext K' A (Submodule.span (𝓞 K) S) = Submodule.span (𝓞 K') (e1 K' A '' S) := by
  rw [ext_eq]
  apply le_antisymm
  · apply Submodule.span_le.2
    rintro _ ⟨y, hy, rfl⟩
    induction hy using Submodule.span_induction with
    | mem z hz => exact Submodule.subset_span ⟨z, hz, rfl⟩
    | zero => rw [SetLike.mem_coe, base_change_emb_zero]; exact Submodule.zero_mem _
    | add y z _ _ hy hz => rw [SetLike.mem_coe, root_of_unity_character_add]; exact Submodule.add_mem _ hy hz
    | smul r y _ hy => rw [SetLike.mem_coe, base_change_emb_smul]; exact Submodule.smul_mem _ _ hy
  · exact Submodule.span_mono (Set.image_mono Submodule.subset_span)
end Formalism.L2.Geo.ExtensionFiltration.ExtInvMu
