-- Prove2me | solution 2 for GlobalTheory.ThK.HypPl.hypMap_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:40:55.204119+00:00
-- url     : https://prove2.me/submissions/412ff3e3-8dc1-493b-9fb3-ad39c93eb659

import Mathlib
import Definitions.hex_8c.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemAutSub
import Definitions.hex_13.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoC
import Definitions.hex_bd.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetNeZeroOfIsHypPl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.HypPl
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E} {n n₁ : ℕ} {Y : Spc F E n} {Y₁ : Spc F E n₁} {H : Plane E n n₁}
theorem solution (H : Plane E n n₁) (p : E × (Fin n₁ → E) × E) :
    hypMap H p = p.1 • H.x + H.ι *ᵥ p.2.1 + p.2.2 • H.y := by 
  rfl
