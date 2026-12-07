-- Prove2me | solution 1 for GlobalTheory.SchrLocConst.shiftB_locOp_locallyConstant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:30:39.770534+00:00
-- url     : https://prove2.me/submissions/af0290c3-020b-4567-a228-98ce8eb09bad

import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_31.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalOperatorIdeleConstant
import Theorems.hex_1a.hex_1b.Thm_GlobalTheory_SchrLocConst_isLocallyConstant_schr
import Theorems.hex_d9.hex_37.Thm_GlobalTheory_SchrLocConst_exists_linear_locCo_shift
import Theorems.hex_c5.hex_e4.Thm_GlobalTheory_ThK_locOp_rho
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.SchrLocConst
open scoped GlobalTheory.VacAny
namespace GlobalTheory.SchrLocConst
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (B : Base F E) {n d n₁ d₁ : ℕ} {X : Spc F E n} {W : Spc F E d} (M : Model σ X W) (H : Plane E n n₁)
    (H' : Plane E d d₁), Continuous B.ψ → ∀ (v : Pl F), ∀ ψ ∈ SB (Fin n × Fin d → Fv F v),
    ∃ g : (Fv F v ⊗[F] E) → (Fin n × Fin d → Fv F v) → ℂ, IsLocallyConstant g ∧
      ∀ l ∈ idelesAt E (evFin F v), locOp v (M.co.rho B.ψ (partFin v (shiftB σ H H' l))) ψ =
        g ((GlobalTheory.Doubling.unitFin F E v l : (Fv F v ⊗[F] E)ˣ) : Fv F v ⊗[F] E) := by
  intro F E _ _ _ _ _ σ B n d n₁ d₁ X W M H H' hψ v ψ hψs
  obtain ⟨L, hL⟩ := exists_linear_locCo_shift F E σ M H H' v
  haveI : IsModuleTopology (Fv F v) (Fv F v ⊗[F] E) := ⟨rfl⟩
  refine ⟨fun x => schr (GlobalTheory.LatVac.psiAt B.ψ v) (L x) ψ,
    (isLocallyConstant_schr B.ψ hψ v hψs).comp_continuous (IsModuleTopology.continuous_of_linearMap L), fun l _ => ?_⟩
  rw [(locOp_rho M.co hψ v _ hψs).2, shiftB, hL]
  rfl
end GlobalTheory.SchrLocConst
