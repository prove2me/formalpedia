-- Prove2me | solution 2 for GlobalTheory.FrameStep.cT_map
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:01:24.742031+00:00
-- url     : https://prove2.me/submissions/2d95ecd6-0575-4dfc-8381-982a10a84962

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_ad.hex_03.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryStabilizerAnisotropicVectorEquivComplemen
import Theorems.hex_11.hex_ac.Thm_Formalism_UG_P_cT_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx
open scoped TensorProduct NNReal ENNReal
noncomputable section
open GlobalTheory GlobalTheory.FrameStep
open Formalism.UG (cT cT_mul cT_one UJ)
variable {F E : Type} [Field F] [Field E] [Algebra F E] (σ : E →ₐ[F] E)
theorem solution (R : Type) [CommRing R] [Algebra F R] {p q : Type} (U : Matrix p q E) :
    cT (sigR R σ) (U.map (inclR R)) = (cT (σ : E →+* E) U).map (inclR (F := F) R) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
