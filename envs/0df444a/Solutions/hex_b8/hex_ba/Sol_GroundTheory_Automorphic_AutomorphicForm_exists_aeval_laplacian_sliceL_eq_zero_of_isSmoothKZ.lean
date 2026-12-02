-- Prove2me | solution 1 for GroundTheory.Automorphic.AutomorphicForm.exists_aeval_laplacian_sliceL_eq_zero_of_isSmoothKZ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T10:15:22.249799+00:00
-- url     : https://prove2.me/submissions/149d7c77-d0f0-45a8-b0c9-dee96f83d208

import Mathlib
import Definitions.hex_23.hex_b4.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStructure
import Definitions.hex_1d.hex_0f.Def_GroundTheory_AutomorphicForms_GKModules_Casimir
import Definitions.hex_8e.hex_42.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_DcAevalIntertwineAlt
import Definitions.hex_ba.hex_d0.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableLaplacian
import Theorems.hex_05.hex_12.Thm_GroundTheory_Automorphic_AutomorphicForm_exists_monic_aeval_apply_eq_zero
import Theorems.hex_28.hex_53.Thm_GroundTheory_Automorphic_AutomorphicForm_map_aeval_apply_of_intertwine
import Theorems.hex_bc.hex_f7.Thm_GroundTheory_Automorphic_AutomorphicForm_sliceL_uAction
import Theorems.hex_ed.hex_05.Thm_GroundTheory_Automorphic_AutomorphicForm_rightUAction_laplacianU
import Theorems.hex_e1.hex_29.Thm_GroundTheory_Automorphic_AutomorphicForm_laplacianU_eq_casimir_add
import Theorems.hex_e2.hex_a2.Thm_P2M_GroundTheory_Automorphic_AutomorphicForm_uAction___mem_archKSpan_f311cb36cfc8
import Theorems.hex_68.hex_9a.Thm_GroundTheory_Automorphic_AutomorphicForm_uAction_mem_zkArchSpan
import Theorems.hex_1f.hex_4a.Thm_GroundTheory_Automorphic_AutomorphicForm_self_mem_zkArchSpan
import Theorems.hex_92.hex_0d.Thm_GroundTheory_Automorphic_AutomorphicForm_finiteDimensional_zkArchSpan
import Theorems.hex_86.hex_7e.Thm_GroundTheory_Automorphic_AutomorphicForm_IsSmoothKZ_uAction
import Theorems.hex_79.hex_9c.Thm_GroundTheory_Automorphic_AutomorphicForm_isExpLieAlgebra
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_7e.hex_cb.Thm_GroundTheory_Automorphic_casimir_mem_center


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.AutomorphicForm
set_option linter.unusedSectionVars false
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
open Reduction
variable (φ : archSmooth K n)
namespace GroundTheory.Automorphic.AutomorphicForm
theorem _root_.solution {φ : AdelicGLn.AdelicGL K n → ℂ}
    (hφ : IsSmoothKZ φ) {d : ℕ} (b : Module.Basis (Fin d) ℝ (isExpLieAlgebra K n).lieSubalgebra)
    (ε : Fin d → ℝ) (B : LinearMap.BilinForm ℝ (isExpLieAlgebra K n).lieSubalgebra)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) (horth : ∀ i j, B (b i) (b j) = if i = j then ε i else 0)
    (hsymm : ∀ X Y : (isExpLieAlgebra K n).lieSubalgebra, B X Y = B Y X)
    (hinv : ∀ X Y Z : (isExpLieAlgebra K n).lieSubalgebra, B ⁅X, Y⁆ Z = -B Y ⁅X, Z⁆)
    (hK : ∀ i, ε i = -1 → ∀ t : ℝ,
      (isExpLieAlgebra K n).expG (t • (isExpLieAlgebra K n).ofLie (b i)) ∈ archCompact K n) :
    ∃ P : Polynomial ℂ, P.Monic ∧ 0 < P.natDegree ∧ ∀ g,
      Polynomial.aeval ((isExpLieAlgebra K n).laplacian (F := ℂ) b) P
        (sliceL g ⟨φ, hφ.isSmooth.1⟩) = 0 := by
  set φ' : archSmooth K n := ⟨φ, hφ.isSmooth.1⟩
  have hKf : IsKFinite ((φ' : archSmooth K n) : AdelicGLn.AdelicGL K n → ℂ) := hφ.isKFinite
  have hZ : IsZFinite φ' := hφ.isZFinite
  have := finiteDimensional_zkArchSpan φ' hKf hZ
  have hε2 : ∀ i, ε i * ε i = 1 := fun i => by rcases hε i with e | e <;> rw [e] <;> norm_num
  have hΩ : casimir b ε ∈ (isExpLieAlgebra K n).centerU :=
    casimir_mem_center hε2 horth hsymm hinv

  have hsum : ∀ ψ ∈ archKSpan φ', (∑ i, (1 - ε i) •
      uAction (UniversalEnvelopingAlgebra.ι ℝ (b i))
        (uAction (UniversalEnvelopingAlgebra.ι ℝ (b i)) ψ)) ∈ archKSpan φ' := by
    intro ψ hψ
    refine Submodule.sum_mem _ fun i _ => ?_
    rcases hε i with e | e
    · rw [e, sub_self, zero_smul]; exact Submodule.zero_mem _
    · exact Submodule.smul_of_tower_mem _ _
        (uAction_ι_mem_archKSpan φ' hKf _ (hK i e) (uAction_ι_mem_archKSpan φ' hKf _ (hK i e) hψ))

  have hgen : ∀ z ∈ (isExpLieAlgebra K n).centerU, ∀ ψ ∈ archKSpan φ',
      uAction (laplacianU K n b) (uAction z ψ) ∈ zkArchSpan φ' := by
    intro z hz ψ hψ
    have hc : laplacianU K n b * z = z * laplacianU K n b :=
      Subalgebra.mem_center_iff.1 hz (laplacianU K n b)
    have e : uAction (laplacianU K n b) (uAction z ψ) = uAction (z * casimir b ε) ψ +
        uAction z (∑ i, (1 - ε i) • uAction (UniversalEnvelopingAlgebra.ι ℝ (b i))
          (uAction (UniversalEnvelopingAlgebra.ι ℝ (b i)) ψ)) := by
      rw [← Module.End.mul_apply, ← map_mul, hc, map_mul, Module.End.mul_apply,
        laplacianU_eq_casimir_add b ε, map_add, LinearMap.add_apply, map_add, map_mul,
        Module.End.mul_apply, map_sum, LinearMap.sum_apply]
      congr 2
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, map_mul, LinearMap.smul_apply, Module.End.mul_apply]
    rw [e]
    exact Submodule.add_mem _ (uAction_mem_zkArchSpan φ' (Subalgebra.mul_mem _ hz hΩ) hψ)
      (uAction_mem_zkArchSpan φ' hz (hsum ψ hψ))
  have hV : ∀ w ∈ zkArchSpan φ', uAction (laplacianU K n b) w ∈ zkArchSpan φ' := by
    intro w hw
    refine Submodule.span_induction
      (p := fun w _ => uAction (laplacianU K n b) w ∈ zkArchSpan φ') ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨z, hz, ψ, hψ, rfl⟩
      exact hgen z hz ψ hψ
    · rw [map_zero]; exact Submodule.zero_mem _
    · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
    · intro c x _ hx; rw [map_smul]; exact Submodule.smul_mem _ c hx
  obtain ⟨P, hPm, hPd, hP⟩ := exists_monic_aeval_apply_eq_zero (uAction (laplacianU K n b))
    (zkArchSpan φ') hV (self_mem_zkArchSpan φ')
  refine ⟨P, hPm, hPd, fun g => ?_⟩
  have := map_aeval_apply_of_intertwine (sliceL g) (A := uAction (laplacianU K n b))
    (B := (isExpLieAlgebra K n).laplacian (F := ℂ) b)
    (fun m => by rw [sliceL_uAction, rightUAction_laplacianU]) P φ'
  rw [hP, map_zero] at this
  exact this.symm
end GroundTheory.Automorphic.AutomorphicForm
