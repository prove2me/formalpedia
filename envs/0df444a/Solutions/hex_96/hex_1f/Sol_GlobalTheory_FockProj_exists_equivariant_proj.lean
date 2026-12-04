-- Prove2me | solution 1 for GlobalTheory.FockProj.exists_equivariant_proj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T07:10:37.012676+00:00
-- url     : https://prove2.me/submissions/77d62940-79cd-449e-b60b-2a53fd5d7908

import Mathlib
import Definitions.hex_f7.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetSNeZero
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FischerDecompositionFockNoncompactParts
import Definitions.hex_b9.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockAdjoints
import Definitions.hex_01.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockAdjointOrthogonalInjective
import Definitions.hex_b2.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockInvariantSubspaceEquivariantProjection
import Theorems.hex_b1.hex_a1.Thm_GlobalTheory_FockProj_isCompl_orth
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_4c.hex_1f.Thm_GlobalTheory_FischerParts_exists_fockIP
import Theorems.hex_58.hex_17.Thm_GlobalTheory_FockAdj_fock_adjoints


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Formalism.BasicNotions.TH GlobalTheory.CharPair GlobalTheory.FockAlg
open GlobalTheory GlobalTheory.FockProj
variable {σ : Type} [DecidableEq σ] {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {ι : MvPolynomial σ ℂ →ₗ[ℂ] H}
namespace GlobalTheory.FockProj
theorem _root_.solution : ∀ (p q r s : ℕ) (W : Submodule ℂ (Pol p q r s)),
    (∀ Z, ∀ f ∈ W, fockAct1 p q r s Z f ∈ W) → (∀ f ∈ W, ∀ n, homogeneousComponent n f ∈ W) →
    ∃ π : Pol p q r s →ₗ[ℂ] Pol p q r s, (∀ f, π f ∈ W) ∧ (∀ f ∈ W, π f = f) ∧
      ∀ Z f, π (fockAct1 p q r s Z f) = fockAct1 p q r s Z (π f) := by
  intro p q r s W hst hgr
  obtain ⟨ι, hι, hinj⟩ := GlobalTheory.FischerParts.exists_fockIP (Ln p q r s)
  set C : Submodule ℂ (Pol p q r s) := (W.map ι)ᗮ.comap ι with hCdef
  have hc : IsCompl W C := isCompl_orth hι hinj W hgr
  have hCst : ∀ Z, ∀ u ∈ C, fockAct1 p q r s Z u ∈ C := by
    intro Z u hu
    rw [hCdef, Submodule.mem_comap, Submodule.mem_orthogonal] at hu ⊢
    rintro v ⟨w, hw, rfl⟩
    rw [inner_eq_zero_symm,
      (GlobalTheory.FockAdj.fock_adjoints p q r s _ ι hι).2.1 Z u w, inner_eq_zero_symm]
    exact hu _ (Submodule.mem_map_of_mem (hst _ w hw))
  let π : Pol p q r s →ₗ[ℂ] Pol p q r s := W.subtype ∘ₗ W.linearProjOfIsCompl C hc
  have hmem : ∀ f, π f ∈ W := fun f => (W.linearProjOfIsCompl C hc f).2
  have hπW : ∀ f ∈ W, π f = f := fun f hf =>
    congrArg Subtype.val (Submodule.linearProjOfIsCompl_apply_left hc ⟨f, hf⟩)
  have hπC : ∀ u ∈ C, π u = 0 := fun u hu => by
    have h0 := (Submodule.linearProjOfIsCompl_apply_eq_zero_iff hc).2 hu
    exact (congrArg Subtype.val h0).trans rfl
  have hsub : ∀ f, f - π f ∈ C := fun f => by
    have key : W.linearProjOfIsCompl C hc (π f) = W.linearProjOfIsCompl C hc f :=
      Submodule.linearProjOfIsCompl_apply_left hc (W.linearProjOfIsCompl C hc f)
    have h1 := (W.linearProjOfIsCompl C hc).map_sub f (π f)
    rw [key, sub_self] at h1
    exact (Submodule.linearProjOfIsCompl_apply_eq_zero_iff hc).1 h1
  refine ⟨π, hmem, hπW, fun Z f => ?_⟩
  have hf : f = π f + (f - π f) := (add_sub_cancel _ _).symm
  conv_lhs => rw [hf]
  rw [map_add, map_add, hπW _ (hst Z _ (hmem f)), hπC _ (hCst Z _ (hsub f)), add_zero]
end GlobalTheory.FockProj
