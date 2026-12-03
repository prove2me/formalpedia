-- Prove2me | solution 1 for GroundTheory.Automorphic.ContragredientTranspose.distribution_transpose_invariant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T09:07:39.865269+00:00
-- url     : https://prove2.me/submissions/16a4d555-80e7-4612-9730-1a41b3393fc6

import Mathlib
import Definitions.hex_3b.hex_3a.Def_GroundTheory_AutomorphicForms_WhittakerOrbit
import Definitions.hex_1d.hex_13.Def_GroundTheory_AutomorphicForms_WhittakerCriterion
import Definitions.hex_1d.hex_7b.Def_GroundTheory_AutomorphicForms_WhittakerGroups
import Definitions.hex_52.hex_94.Def_GroundTheory_AutomorphicForms_WhittakerDistribution
import Definitions.hex_90.hex_e1.Def_GroundTheory_AutomorphicForms_ContragredientTranspose_MatrixSimilarity
import Definitions.hex_05.hex_8a.Def_GroundTheory_AutomorphicForms_ContragredientTranspose_GelfandKazhdan
import Theorems.hex_13.hex_26.Thm_GroundTheory_Automorphic_ContragredientTranspose_thetaT_apply
import Theorems.hex_1b.hex_c3.Thm_GroundTheory_Automorphic_ContragredientTranspose_transposeHomeo_apply
import Theorems.hex_82.hex_ba.Thm_GroundTheory_Automorphic_ContragredientTranspose_mem_relT_univ
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_f1.hex_31.Thm_GroundTheory_Automorphic_Whittaker_transl_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.Whittaker.transl_apply


attribute [local simp] GroundTheory.Automorphic.ContragredientTranspose.transposeHomeo_apply

set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.ContragredientTranspose
open Set Filter Topology MulAction Matrix GroundTheory.Automorphic.Whittaker
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
namespace GroundTheory.Automorphic.ContragredientTranspose
theorem _root_.solution
    (D : Module.Dual ℂ (locallyConstantCompactSupport (GL (Fin n) F) ℂ ℂ))
    (hD : ∀ (g : GL (Fin n) F) (f : locallyConstantCompactSupport (GL (Fin n) F) ℂ ℂ),
      D (biTranslL g g f) = D f)
    (f : locallyConstantCompactSupport (GL (Fin n) F) ℂ ℂ) :
    D (compHomeoL transposeHomeo f) = D f := by
  set E : Module.Dual ℂ (locallyConstantCompactSupport (GL (Fin n) F) ℂ ℂ) :=
    D - D ∘ₗ compHomeoL transposeHomeo with hE
  have hττ : ∀ f : locallyConstantCompactSupport (GL (Fin n) F) ℂ ℂ,
      compHomeoL transposeHomeo (compHomeoL transposeHomeo f) = f := fun f =>
    Subtype.ext (funext fun x => by simp [compHomeoL])
  have hτbi : ∀ (g : GL (Fin n) F) (f : locallyConstantCompactSupport (GL (Fin n) F) ℂ ℂ),
      compHomeoL transposeHomeo (biTranslL g g f) =
        biTranslL (thetaT g) (thetaT g) (compHomeoL transposeHomeo f) := fun g f =>
    Subtype.ext (funext fun x => by
      simp only [compHomeoL, LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply,
        transposeHomeo_apply, coe_biTranslL, thetaT_apply, inv_inv, transposeGL_mul,
        transposeGL_inv, transposeGL_transposeGL]
      simp only [mul_assoc])

  set K : Submodule ℂ (GL (Fin n) F → ℂ) :=
    (LinearMap.ker E).map (locallyConstantCompactSupport (GL (Fin n) F) ℂ ℂ).subtype
  have hK : relT (univ : Set (GL (Fin n) F)) ≤ K := by
    refine sup_le (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨k, f, hf, rfl⟩
      let f' : locallyConstantCompactSupport (GL (Fin n) F) ℂ ℂ := ⟨f, hf.1⟩
      let g := ConjAct.ofConjAct k
      refine ⟨biTranslL g g f' - f', ?_, ?_⟩
      · show E _ = 0
        rw [map_sub, hE, LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.comp_apply,
          LinearMap.comp_apply, hτbi, hD, hD]
        abel
      · funext x
        simp only [Submodule.subtype_apply, Submodule.coe_sub, coe_biTranslL, Pi.sub_apply,
          transl_apply, MonoidHom.one_apply, one_smul, ConjAct.smul_def, ConjAct.ofConjAct_inv,
          inv_inv, f', g]
    · rintro _ ⟨f, hf, rfl⟩
      let f' : locallyConstantCompactSupport (GL (Fin n) F) ℂ ℂ := ⟨f, hf.1⟩
      refine ⟨f' + compHomeoL transposeHomeo f', ?_, ?_⟩
      · show E _ = 0
        rw [map_add, hE, LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.comp_apply,
          LinearMap.comp_apply, hττ]
        abel
      · rfl
  obtain ⟨k, hk, hkf⟩ := hK (mem_relT_univ f.2)
  have hkf' : k = f := Subtype.ext hkf
  rw [hkf'] at hk
  have : E f = 0 := hk
  rw [hE, LinearMap.sub_apply, LinearMap.comp_apply, sub_eq_zero] at this
  exact this.symm
end GroundTheory.Automorphic.ContragredientTranspose
