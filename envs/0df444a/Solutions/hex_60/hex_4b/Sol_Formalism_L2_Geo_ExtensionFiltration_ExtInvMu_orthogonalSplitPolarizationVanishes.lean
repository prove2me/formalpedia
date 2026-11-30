-- Prove2me | solution 1 for Formalism.L2.Geo.ExtensionFiltration.ExtInvMu.orthogonalSplitPolarizationVanishes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:24:57.333131+00:00
-- url     : https://prove2.me/submissions/2cefa002-95a2-494e-839a-43b656157419

import Definitions.hex_f4.hex_12.Def_Formalism_LocalToGlobal_LatticeGeometry_OperatorNormFibers_StExtInv
import Definitions.hex_5b.hex_de.Def_Formalism_LocalToGlobal_LatticeGeometry_OperatorNormFibers_PExtInvMuA
import Theorems.hex_70.hex_cd.Thm_Formalism_L2_Geo_ExtensionFiltration_ExtInvMu_index_finset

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
namespace Formalism.L2.Geo.ExtensionFiltration.ExtInvMu
theorem _root_.solution : S2 := by
  intro K K' _ _ _ _ _ _ _ A M N hN hMN h
  obtain ⟨T, rfl⟩ := hN
  have hs : Submodule.span (𝓞 K) (T : Set A.V) = M ⊔ Submodule.span (𝓞 K) (T : Set A.V) :=
    (sup_eq_right.2 hMN).symm
  rw [hs] at h ⊢
  exact index_finset K' A M T h
end Formalism.L2.Geo.ExtensionFiltration.ExtInvMu
