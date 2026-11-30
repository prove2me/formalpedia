-- Prove2me | solution 1 for GlobalTheory.SmoothForms.Reduce.bddDen_of_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T04:47:22.648488+00:00
-- url     : https://prove2.me/submissions/d72f54be-8539-4095-a154-ab3b5b8209eb

import Mathlib
import Definitions.hex_6d.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_DenomBound
import Definitions.hex_f2.hex_09.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CompletedLatticeEqAdelicCompletionAndGram
import Definitions.hex_2d.hex_17.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FinitePartPreservesFormDetNormOne
import Definitions.hex_65.hex_77.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_RationalPointsAdelicUnitaryEqUnitary
import Definitions.hex_b3.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicElementLatticeFullAndCompletion
import Definitions.hex_ef.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryLatticeSelfDualTraceForm
import Definitions.hex_2c.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_UnitaryReductionPolynomialHeightBound
import Theorems.hex_d9.hex_b0.Thm_GlobalTheory_SmoothForms_Reduce_den_mul_mul
import Theorems.hex_5e.hex_af.Thm_GlobalTheory_SmoothForms_Reduce_den_hat
import Theorems.hex_42.hex_2b.Thm_GlobalTheory_SmoothForms_Reduce_finHom_eq
import Theorems.hex_06.hex_57.Thm_GlobalTheory_SmoothForms_Reduce_den_cT
import Theorems.hex_93.hex_78.Thm_GlobalTheory_Member_RatElt_fin_eq
import Theorems.hex_b7.hex_b2.Thm_GlobalTheory_Member_RatElt_rational_elements
import Theorems.hex_9b.hex_19.Thm_GlobalTheory_Member_latG_lattice_and_completion


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.SmoothForms Matrix NumberField
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
attribute [local instance 100] LieRing.ofAssociativeRing
open GlobalTheory GlobalTheory.SmoothForms GlobalTheory.SmoothForms.Reduce
variable {D : D7}
namespace GlobalTheory.SmoothForms.Reduce
theorem _root_.solution : ∀ (D : D7) (V : HSp D) (T : Set (GL (Fin V.rank) D.host.E)), T.Finite → ∃ d : ℕ, 0 < d ∧ ∀ (g γ : GA D V) (γ' : GL (Fin V.rank) D.host.E), ∀ Q ∈ T, GlobalTheory.Member.IsRat V γ γ' → (∀ j, (fun i => ((γ'⁻¹ * Q : GL (Fin V.rank) D.host.E) : Matrix (Fin V.rank) (Fin V.rank) D.host.E) i j) ∈ Formalism.L2.Pj.latG V g) → BddDen V d (γ * g) := by
  intro D V T hT
  haveI := hT.to_subtype
  obtain ⟨m₀, h₀, H₀⟩ := den_hat _ (GlobalTheory.Member.latG_lattice_and_completion D V 1).1
  obtain ⟨m₁, h₁, H₁⟩ := den_mul_mul (D := D) (fun _ : T => 1)
    fun Q : T => ((Q.1⁻¹ : GL (Fin V.rank) D.host.E) : Matrix (Fin V.rank) (Fin V.rank) D.host.E)
  obtain ⟨m₂, h₂, H₂⟩ := den_mul_mul (D := D) (fun _ : Unit => V.gram⁻¹) fun _ => V.gram
  refine ⟨m₂ * (m₁ * m₀), by positivity, fun g γ γ' Q hQ hr hcol => ?_⟩
  set ι := inclR (F := D.host.F) (E := D.host.E) (Af D.host.F) with hι
  have hZ : ∀ i j, m₀ • ((finHom V g⁻¹).1 * ((γ'⁻¹ * Q : GL (Fin V.rank) D.host.E) :
      Matrix (Fin V.rank) (Fin V.rank) D.host.E).map ι) i j ∈ intAE D := by
    intro i j
    have h1 := hcol j
    rw [← SetLike.mem_coe, (GlobalTheory.Member.latG_lattice_and_completion D V g).2.2.1] at h1
    obtain ⟨z, hz, e⟩ := h1
    have e2 : (finHom V g⁻¹).1 *ᵥ ((finHom V g).1 *ᵥ z) = z := by
      rw [Matrix.mulVec_mulVec, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one, one_mulVec]
    rw [e] at e2
    have := H₀ z hz i
    rw [← e2] at this
    exact this
  have hinv : ∀ i j, (m₁ * m₀) • (finHom V (γ * g)⁻¹).1 i j ∈ intAE D := by
    intro i j
    have := H₁ ⟨Q, hQ⟩ _ _ hZ i j
    rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul, Matrix.mul_assoc, ← Matrix.map_mul,
      ← Units.val_mul, mul_inv_cancel_right,
      ← GlobalTheory.Member.RatElt.fin_eq ((GlobalTheory.Member.RatElt.rational_elements D V).2.2.2.1 γ γ' γ γ' hr hr).2,
      ← Units.val_mul, ← map_mul, ← _root_.mul_inv_rev] at this
    exact this
  intro i j
  constructor
  · have := H₂ () _ _ (den_cT _ hinv) i j
    rw [finHom_eq] at this
    exact this
  · rw [mul_smul]
    exact AddSubgroup.nsmul_mem _ (hinv i j) _
end GlobalTheory.SmoothForms.Reduce
