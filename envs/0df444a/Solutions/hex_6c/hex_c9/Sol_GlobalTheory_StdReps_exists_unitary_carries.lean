-- Prove2me | solution 1 for GlobalTheory.StdReps.exists_unitary_carries
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:51:50.078912+00:00
-- url     : https://prove2.me/submissions/c0a8e355-50b0-4eec-990d-07e87b41515f

import Mathlib
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_a3.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_StrongApproximationUnitaryCongruence
import Definitions.hex_d6.hex_73.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_StandardDeterminantUnit
import Definitions.hex_5f.hex_47.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsUnitaryCarries
import Theorems.hex_b1.hex_3a.Thm_GlobalTheory_StdReps_Carries_eventually
import Theorems.hex_03.hex_a0.Thm_GlobalTheory_StdReps_exists_carries
import Theorems.hex_ca.hex_77.Thm_GlobalTheory_StdReps_exists_idem
import Theorems.hex_44.hex_18.Thm_GlobalTheory_StdReps_tendsto_comb
import Theorems.hex_9f.hex_3d.Thm_GlobalTheory_UnApprox_exists_seq
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.StdReps
open Formalism.L2.Col Formalism.HermitianLatticesTheory
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
variable [StarRing E]
theorem solution {ST : Finset (HeightOneSpectrum (𝓞 E))} (hST : GlobalTheory.IndefiniteRowSideFullHecke.StandardDeterminantUnit.SplitNonConj ST)
    {N : Submodule (𝓞 E) (Sp E n)} (hN : Submodule.IsLattice E N) :
    ∃ g : Matrix (Fin n) (Fin n) E, gᴴ * g = 1 ∧ ∀ P ∈ ST, Carries P N g := by
  classical
  choose e he1 he0 hes using fun P : ST => exists_idem hST P.2
  have he0' : ∀ Q P : ST, P ≠ Q → Tendsto (fun k => abv Q.1 (e P k)) atTop (𝓝 0) :=
    fun Q P h => he0 P Q.1 Q.2 fun h' => h (Subtype.ext h'.symm)
  choose A hA using fun P : ST => exists_carries P.1 hN
  have ev1 : ∀ᶠ k in atTop, ∀ Q : ST, Carries Q.1 N (∑ P, e P k • A P) := by
    refine eventually_all.2 fun Q => (hA Q).eventually fun i j => ?_
    simpa [Matrix.sum_apply] using tendsto_comb e Q (he1 Q) (he0' Q) fun P => A P i j
  obtain ⟨k0, hk0⟩ := ev1.exists
  obtain ⟨g, hg, hlim⟩ := GlobalTheory.UnApprox.exists_seq (G := (1 : Matrix (Fin n) (Fin n) E)) conjTranspose_one (by simp)
    (∑ P, e P k0 • A P) (fun k => ∑ P, e P k)
  have ev2 : ∀ᶠ k in atTop, ∀ Q : ST, Carries Q.1 N (g k) := by
    refine eventually_all.2 fun Q => (hk0 Q).eventually (hlim _ ?_ ?_)
    · simpa using tendsto_comb e Q (he1 Q) (he0' Q) fun _ => 1
    · let _ : NormedField E := (abv Q.1).toNormedField
      have t : Tendsto (fun k => ∑ P, star (e P k)) atTop (𝓝 (∑ _P : ST, (0 : E))) :=
        tendsto_finsetSum _ fun P _ => tendsto_zero_iff_norm_tendsto_zero.2 (hes P Q.1 Q.2)
      rw [Finset.sum_const_zero] at t
      simp only [star_sum]
      exact tendsto_zero_iff_norm_tendsto_zero.1 t
  obtain ⟨k, hk⟩ := ev2.exists
  refine ⟨g k, ?_, fun P hP => hk ⟨P, hP⟩⟩
  have := hg k
  rw [Matrix.mul_one] at this
  exact mul_eq_one_comm.1 this
