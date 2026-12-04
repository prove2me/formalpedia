-- Prove2me | solution 1 for PositivityTheory.ThKEnd.Cusp.conj_N
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T17:27:26.578596+00:00
-- url     : https://prove2.me/submissions/25520d0e-acd5-45bd-b248-932a914e6f76

import Definitions.hex_d2.hex_94.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_IsAvLeft
import Definitions.hex_fe.hex_83.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_UnipotentGroups_IsFrPlane
import Definitions.hex_4b.hex_1a.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_AvLine
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_b5.hex_2a.Thm_GlobalTheory_Mem_VolExists_mat_mul
import Theorems.hex_7a.hex_21.Thm_PositivityTheory_ThKEnd_Grp_fa_inc
import Theorems.hex_21.hex_0d.Thm_PositivityTheory_ThKEnd_Grp_fa_mat
import Theorems.hex_56.hex_2f.Thm_PositivityTheory_ThKEnd_Grp_incM_mulVec
import Theorems.hex_94.hex_76.Thm_PositivityTheory_ThKEnd_Grp_mat_mul_inv
import Theorems.hex_93.hex_c1.Thm_PositivityTheory_ThKEnd_Grp_unipU_eq
import Theorems.hex_9a.hex_3e.Thm_PositivityTheory_ThKF_inclR_inj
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
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Cusp
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK PositivityTheory.ThKEnd.Grp PositivityTheory.ThKEnd.Two
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {d j : ℕ}
  {W : Spc F E d} {u u' : Matrix (Fin d) (Fin j) E}
namespace PositivityTheory.ThKEnd.Cusp
theorem _root_.solution {γ : UA σ W.J} {g g' : Matrix (Fin d) (Fin d) E} (e : mat γ = incM F g) (e' : mat γ⁻¹ = incM F g')
    {U U' : Submodule E (Fin d → E)} (h1 : ∀ z ∈ U, g *ᵥ z ∈ U') (h2 : ∀ z ∈ U', g' *ᵥ z ∈ U) (s : UA σ W.J) (hs : s ∈ unipU σ W U) :
    γ * s * γ⁻¹ ∈ unipU σ W U' := by
  obtain ⟨a, b⟩ := ((unipU_eq U).choose_spec.choose_spec.2 s).1 hs
  have k : ∀ z, mat (γ * s * γ⁻¹) *ᵥ incV F z = mat γ *ᵥ (mat s *ᵥ incV F (g' *ᵥ z)) := fun z => by
    rw [mat_mul, mat_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, e', incM_mulVec]
  have k' : ∀ z, mat γ *ᵥ incV F (g' *ᵥ z) = incV F z := fun z => by
    rw [← incM_mulVec, ← e', Matrix.mulVec_mulVec, mat_mul_inv, Matrix.one_mulVec]
  refine ((unipU_eq U').choose_spec.choose_spec.2 _).2 ⟨fun z hz => by rw [k, a _ (h2 z hz), k'], fun z hz => ?_⟩
  have := b (g' *ᵥ z) fun x hx => PositivityTheory.ThKF.inclR_inj (F := F) (by
    rw [← fa_inc, ← fa_mat γ, k', e, incM_mulVec, fa_inc, hz _ (h1 x hx)])
  rw [k, ← k' z, ← Matrix.mulVec_sub]
  refine (Submodule.span_le (p := (Submodule.span (AE F E) (incV F '' (U' : Set (Fin d → E)))).comap (mat γ).mulVecLin)).2 ?_ this
  rintro _ ⟨x, hx, rfl⟩
  exact Submodule.subset_span ⟨_, h1 x hx, by rw [Matrix.mulVecLin_apply, e, incM_mulVec]⟩
end PositivityTheory.ThKEnd.Cusp
