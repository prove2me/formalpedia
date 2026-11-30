-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_EulerVar_hyps_e35d72706b88
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:43:02.608849+00:00
-- url     : https://prove2.me/submissions/e288e615-7a49-4153-be27-80679a4e3e8d

import Mathlib
import Definitions.hex_a0.hex_bb.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsMoreFurther
import Definitions.hex_6f.hex_8b.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_IsMultiHomogIdealSpanSingleton
import Definitions.hex_0d.hex_a7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_CechHcSubsingletonOfBlock
import Theorems.hex_27.hex_26.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_cechHc_subsingleton_of_block_8737441a666c
import Theorems.hex_fc.hex_ff.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_isMultiHomogIdeal_span_singleton_c8d0b884ca6f


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (cechHc quotPart Cell CechC cellMon cechZc cechBc)
noncomputable section
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
namespace EulerVar
theorem _root_.solution :
    let v : (Σ _ : Unit, Fin 1) := ⟨(), 0⟩
    let V : Ideal (MvPolynomial (Σ _ : Unit, Fin 1) ℚ) := Ideal.span {X v}
    NumbersDVR.IsMultiHomogIdeal V ∧
      (∀ (m : Unit → ℤ) (i : ℕ), FiniteDimensional ℚ (cechHc (fun _ : Unit => Fin 1) (quotPart ℚ V) m i)) ∧
      (∀ (m : Unit → ℤ) (i : ℕ), FiniteDimensional ℚ
        (cechHc (fun _ : Unit => Fin 1) (quotPart ℚ (V.colon (Ideal.span {(X v : MvPolynomial (Σ _ : Unit, Fin 1) ℚ)}))) m i)) ∧
      (∀ (m : Unit → ℤ) (i : ℕ), FiniteDimensional ℚ
        (cechHc (fun _ : Unit => Fin 1) (quotPart ℚ (V ⊔ Ideal.span {(X v : MvPolynomial (Σ _ : Unit, Fin 1) ℚ)})) m i)) := by
  intro v V
  have hX : (X v : MvPolynomial (Σ _ : Unit, Fin 1) ℚ) ∈ V := Ideal.subset_span rfl
  have hfin : ∀ W : Ideal (MvPolynomial (Σ _ : Unit, Fin 1) ℚ), (X v : MvPolynomial _ ℚ) ∈ W →
      ∀ (m : Unit → ℤ) (i : ℕ), FiniteDimensional ℚ (cechHc (fun _ : Unit => Fin 1) (quotPart ℚ W) m i) := by
    intro W hW m i
    have := cechHc_subsingleton_of_block (ι := fun _ : Unit => Fin 1) (V := W) (k := ())
      (fun j : Fin 1 => by rw [Subsingleton.elim j 0]; exact hW) m i
    have : Finite (cechHc (fun _ : Unit => Fin 1) (quotPart ℚ W) m i) := Finite.of_subsingleton
    exact Module.Finite.of_finite
  refine ⟨NumbersDVR.isMultiHomogIdeal_span_singleton
    (isWeightedHomogeneous_X ℚ (NumbersDVR.blockWeight (fun _ : Unit => Fin 1)) v), hfin V hX, hfin _ ?_,
    hfin _ (Ideal.mem_sup_left hX)⟩
  rw [Submodule.mem_colon_span_singleton, smul_eq_mul]
  exact V.mul_mem_left _ hX
end EulerVar
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
