-- Prove2me | solution 1 for GlobalTheory.Published.AutFin.Model.hypotheses_met
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:15:55.328342+00:00
-- url     : https://prove2.me/submissions/b033decd-ef03-41fb-92c1-b7847b629100

import Mathlib
import Definitions.hex_be.hex_77.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HarishChandraFinite_65ac4ed5c44bce9e
import Definitions.hex_10.hex_06.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EmbeddingXiZeroNeZero
import Definitions.hex_7c.hex_05.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__FiniteDimensionalCoeffSpan_9d6393cb616e93e2
import Theorems.hex_45.hex_5e.Thm_GlobalTheory_DualPairCompare_exists_infFam
import Theorems.hex_8d.hex_81.Thm_GlobalTheory_Published_AutFin_const_mem_forms
import Theorems.hex_3a.hex_c0.Thm_GlobalTheory_Published_AutFin_exists_isFrameFam
import Theorems.hex_44.hex_b3.Thm_GlobalTheory_Published_AutFin_isContRep_trivial


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.AutFin GlobalTheory.Published.AutFin.Model
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)) (V : HSp D)
namespace GlobalTheory.Published.AutFin.Model
theorem _root_.solution (D : D7) : ∃ (θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)) (_ : IsInfFam θ)
    (ε : D.what₂.Tau → Fin (D.sp.Y 0).rank → Bool)
    (fr : D.what₂.Tau → Matrix (Fin (D.sp.Y 0).rank) (Fin (D.sp.Y 0).rank) ℂ),
    IsFrameFam (D.sp.Y 0) ε fr ∧ IsOpen ((⊤ : Subgroup (GA D (D.sp.Y 0))) : Set (GA D (D.sp.Y 0))) ∧
    (∀ τ, IsContRep (Representation.trivial ℂ (Formalism.REAL.KG (ε τ)) ℂ)) ∧
    Submodule.span ℂ (forms θ (D.sp.Y 0) ⊤ ε fr (fun τ => Representation.trivial ℂ (Formalism.REAL.KG (ε τ)) ℂ)
      (fun _ _ => 0)) ≠ ⊥ := by
  obtain ⟨θ, hθ⟩ := GlobalTheory.DualPairCompare.exists_infFam D
  obtain ⟨ε, fr, h⟩ := exists_isFrameFam (D := D) (D.sp.Y 0) (D.sp.Y_sig 0)
  refine ⟨θ, hθ, ε, fr, h, isOpen_univ, fun _ => isContRep_trivial, fun hb => ?_⟩
  have := Submodule.subset_span (R := ℂ) (const_mem_forms θ (D.sp.Y 0) ⊤ ε fr 1)
  rw [hb] at this
  exact one_ne_zero (congrFun ((Submodule.mem_bot ℂ).1 this) 1)
end GlobalTheory.Published.AutFin.Model
