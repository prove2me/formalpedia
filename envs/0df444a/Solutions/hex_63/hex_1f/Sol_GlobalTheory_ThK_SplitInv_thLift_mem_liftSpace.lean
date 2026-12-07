-- Prove2me | solution 1 for GlobalTheory.ThK.SplitInv.thLift_mem_liftSpace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:08:03.370561+00:00
-- url     : https://prove2.me/submissions/81129e76-a641-41f7-8309-774f32a66220

import Mathlib
import Definitions.hex_ac.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThLiftDef
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_e1.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThLiftMemLiftSpace
import Theorems.hex_76.hex_ed.Thm_GlobalTheory_ThK_SplitInv_rt_one
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LiftConst
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.SplitInv
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n d : ℕ} {X : Spc F E n} {W : Spc F E d}
namespace GlobalTheory.ThK.SplitInv
theorem _root_.solution (om : Rep σ X W) (Φ : (Fin n × Fin d → AF F) → ℂ) (μ : Measure (UA σ W.J))
    (𝓕 : Set (UA σ W.J)) (f : UA σ W.J → ℂ) (v : Pl F) : thLift om Φ μ 𝓕 f ∈ liftSpace om Φ μ 𝓕 f v := by
  refine Submodule.subset_span ⟨om (1, 1) Φ, ⟨1, (UAtSub σ X (evFin F v)).one_mem, 1, (UAtSub σ W (evFin F v)).one_mem, Φ,
    Or.inl rfl, rfl⟩, rt 1 f, ⟨1, (UAtSub σ W (evFin F v)).one_mem, rfl⟩, ?_⟩
  rw [rt_one, show ((1 : UA σ X.J), (1 : UA σ W.J)) = 1 from rfl, map_one, Module.End.one_apply]
end GlobalTheory.ThK.SplitInv
