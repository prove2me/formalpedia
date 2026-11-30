-- Prove2me | solution 1 for Formalism.L2.Geo.ExtensionFiltration.ExtInvMu.ext_sup_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:48:38.453314+00:00
-- url     : https://prove2.me/submissions/02ffd47b-e2c3-49f6-8d83-43b7dff1822e

import Definitions.hex_f4.hex_12.Def_Formalism_LocalToGlobal_LatticeGeometry_OperatorNormFibers_StExtInv
import Definitions.hex_5b.hex_de.Def_Formalism_LocalToGlobal_LatticeGeometry_OperatorNormFibers_PExtInvMuA
import Theorems.hex_39.hex_eb.Thm_Formalism_L2_Geo_ExtensionFiltration_ExtInvMu_ext_eq
import Theorems.hex_5a.hex_10.Thm_Formalism_L2_Geo_ExtensionFiltration_ExtInvMu_ext_span_set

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
theorem _root_.solution (A : HLat K) (P : Submodule (𝓞 K) A.V) (x : A.V) :
    ext K' A (P ⊔ Submodule.span (𝓞 K) {x}) =
      ext K' A P ⊔ Submodule.span (𝓞 K') {e1 K' A x} := by
  have h : P ⊔ Submodule.span (𝓞 K) {x} = Submodule.span (𝓞 K) ((P : Set A.V) ∪ {x}) := by
    rw [Submodule.span_union, Submodule.span_eq]
  rw [h, ext_span_set, Set.image_union, Submodule.span_union, Set.image_singleton, ext_eq]
end Formalism.L2.Geo.ExtensionFiltration.ExtInvMu
