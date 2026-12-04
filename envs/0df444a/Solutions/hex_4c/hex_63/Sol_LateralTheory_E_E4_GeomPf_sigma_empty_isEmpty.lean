-- Prove2me | solution 1 for LateralTheory.E.E4.GeomPf.sigma_empty_isEmpty
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T08:57:50.848486+00:00
-- url     : https://prove2.me/submissions/84fdf3a1-6ee4-4436-8b82-01ed45d5ec69

import Definitions.hex_d2.hex_3e.Def_Development_EtaleCohomology_EtaleSheaves_LeafCompPf
import Definitions.hex_fc.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineBundleGlobalSectionsDimCongrPicardClass
import Definitions.hex_10.hex_b1.Def_Development_EtaleCohomology_EtaleSheaves_LeafCompGeomPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite Topology TopologicalSpace
open LateralTheory LateralTheory.E LateralTheory.E.E4 LateralTheory.E.E4.GeomPf
namespace LateralTheory.E.E4.GeomPf
theorem _root_.solution (Z : Fin 0 → Scheme.{0}) : IsEmpty (∐ Z : Scheme.{0}) :=
  ⟨fun x => IsEmpty.elim (inferInstance : IsEmpty (∅ : Scheme.{0}))
    ((Sigma.desc (fun j : Fin 0 => j.elim0) : (∐ Z) ⟶ (∅ : Scheme.{0})) x)⟩
end LateralTheory.E.E4.GeomPf
