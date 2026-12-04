-- Prove2me | solution 1 for GlobalTheory.RootUnip.hA_smul_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T08:17:12.080023+00:00
-- url     : https://prove2.me/submissions/eab23b63-86b6-4161-a672-0fbc64ed35a3

import Mathlib
import Definitions.hex_3a.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BesselDatumAuxiliaryVectorOrthogonalImage
import Definitions.hex_91.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsContinuousUnitaryRootExchangeMap
import Theorems.hex_9b.hex_26.Thm_GlobalTheory_BesselCompare_hA_add
import Theorems.hex_80.hex_70.Thm_GlobalTheory_BesselCompare_hA_smul
import Theorems.hex_e3.hex_fb.Thm_GlobalTheory_BesselCompare_hA_smul_right


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.BesselData GlobalTheory.RootExch
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.RootUnip
open GlobalTheory.BesselCompare (hA_add hA_smul hA_smul_right)
variable {D : D7} {B : HSp D}
variable {η : AE D} (hη : η * cA D η = 0) {v y : Fin B.rank → AE D} (hy : η • y = y) (hv : hA B v y = 0)
include hη hy
namespace GlobalTheory.RootUnip
theorem _root_.solution (x : Fin B.rank → AE D) : hA B x y • y = 0 := by
  have e : hA B x y = cA D η * hA B x y := by rw [← hA_smul_right, hy]
  rw [e, ← hy, smul_smul, hy, mul_assoc, mul_comm (hA B x y), ← mul_assoc, mul_comm (cA D η), hη, zero_mul,
    zero_smul]
end GlobalTheory.RootUnip
