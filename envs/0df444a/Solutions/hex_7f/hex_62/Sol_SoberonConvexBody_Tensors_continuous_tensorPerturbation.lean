-- Prove2me | solution 1 for SoberonConvexBody.Tensors.continuous_tensorPerturbation
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:38:09.399126+00:00
-- url     : https://prove2.me/submissions/f7dc3d84-49e5-47ce-9a7f-694a91415c24

import Definitions.hex_f0.hex_37.Def_SoberonConvexBody_TensorZeroClassification
import Definitions.hex_dc.hex_1f.Def_SoberonConvexBody_Tensors
import Theorems.hex_bc.hex_ad.Thm_SoberonConvexBody_Tensors_continuous_obstruction

set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Tensors
open Set
namespace SoberonConvexBody.Tensors
theorem _root_.solution : Continuous tensorPerturbation :=
  (continuous_obstruction 1).sub (continuous_obstruction 0)
end SoberonConvexBody.Tensors
