-- Prove2me | solution 1 for GlobalTheory.VolIndepCompare.volumeIndependence_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:53:09.410515+00:00
-- url     : https://prove2.me/submissions/9dc99b67-a647-415d-9b71-f6ca41f2bfdf

import Mathlib
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_5a.hex_1d.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SignatureLatticeIndependence
import Definitions.hex_76.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_IsometryTransportFrames
import Definitions.hex_6b.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsFundamentalDomainIffImageHA
import Theorems.hex_31.hex_1c.Thm_GlobalTheory_VolIndepCompare_lattice_iff
import Theorems.hex_4d.hex_dd.Thm_GlobalTheory_VolIndepCompare_transport_iff
import Theorems.hex_74.hex_da.Thm_GlobalTheory_VolIndepCompare_volume_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.VolIndepCompare
open NumberField MeasureTheory Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice
open scoped TensorProduct
namespace GlobalTheory.VolIndepCompare
theorem _root_.solution (D : D7) :
    GlobalTheory.IndefiniteRowSideFullHecke.SignatureLatticeIndependence.VolumeIndependence D ↔ GlobalTheory.IndefiniteRowSideFullHecke.IsometryTransportFrames.VolIndep D :=
  and_congr (lattice_iff D) (and_congr (transport_iff D) (volume_iff D))
end GlobalTheory.VolIndepCompare
