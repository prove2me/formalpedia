-- Prove2me | solution 1 for GlobalTheory.UPel.HT.LieProj.spectral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T05:19:26.152818+00:00
-- url     : https://prove2.me/submissions/908b375a-5880-4d0e-85a9-882d0e12c690

import Mathlib
import Definitions.hex_73.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_Uniformised
import Definitions.hex_71.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieRepresentationSpectralProjectors
import Theorems.hex_4a.hex_1a.Thm_GlobalTheory_UPel_HT_LieProj_aeval_mul_of_mul_eq
import Theorems.hex_49.hex_ef.Thm_GlobalTheory_UPel_HT_LieProj_X_sub_C_mul_basis
import Theorems.hex_bf.hex_4c.Thm_GlobalTheory_AlgChart_restr_source
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_5b.hex_0c.Thm_GlobalTheory_ProjSpace_ptEquiv_mk
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_bb.hex_5a.Thm_GlobalTheory_TopForm_formMap_dForm
import Theorems.hex_04.hex_f6.Thm_GlobalTheory_altRestrictScalars_apply
import Theorems.hex_1f.hex_47.Thm_GlobalTheory_jacAlt_apply
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
import Theorems.hex_6b.hex_88.Thm_ReciprocityTheory_AnForm_R_WData_image
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AlgChart.restr_source
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.ProjSpace.ptEquiv_mk
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.TopForm.formMap_dForm
attribute [local simp] GlobalTheory.altRestrictScalars_apply
attribute [local simp] GlobalTheory.jacAlt_apply
attribute [local simp] P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
attribute [local simp] P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15



set_option autoImplicit false
open NumberField Polynomial
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT GlobalTheory.UPel.HT.LieProj
namespace GlobalTheory.UPel.HT.LieProj
theorem _root_.solution (K : Type) [Field K] [NumberField K] (g : ℕ) (Φ : K →+* Matrix (Fin g) (Fin g) ℂ) :
    ∃ E : (K →+* ℂ) → Matrix (Fin g) (Fin g) ℂ, (∀ τ, E τ * E τ = E τ) ∧ ∑ τ, E τ = 1 ∧
      (∀ τ x, Φ x * E τ = τ x • E τ) ∧ (∀ τ x, E τ * Φ x = τ x • E τ) := by
  classical
  let pb := Field.powerBasisOfFiniteOfSeparable ℚ K
  let θ := pb.gen
  let T := Φ θ
  let f : ℂ[X] := (minpoly ℚ θ).map (algebraMap ℚ ℂ)
  let S : Finset ℂ := f.roots.toFinset
  have hfmon : f.Monic := (minpoly.monic (Algebra.IsIntegral.isIntegral θ)).map _
  have hnod : f.roots.Nodup := nodup_roots (Polynomial.Separable.map (Algebra.IsSeparable.isSeparable ℚ θ))
  have hnodal : Lagrange.nodal S id = f := by
    rw [Lagrange.nodal]
    conv_rhs => rw [(IsAlgClosed.splits f).eq_prod_roots_of_monic hfmon]
    rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val, hnod.dedup]
    rfl
  have hfT : aeval T f = 0 := by
    rw [aeval_map_algebraMap, show T = Φ.toRatAlgHom θ from rfl, aeval_algHom_apply, minpoly.aeval, map_zero]
  have hroot : ∀ r : ℂ, r ∈ S ↔ aeval r (minpoly ℚ θ) = 0 := by
    intro r
    rw [Multiset.mem_toFinset, mem_roots hfmon.ne_zero, IsRoot.def, eval_map_algebraMap]
  have hmemS : ∀ τ : K →+* ℂ, τ θ ∈ S := by
    intro τ
    rw [hroot, show τ θ = τ.toRatAlgHom θ from rfl, aeval_algHom_apply, minpoly.aeval, map_zero]
  have himage : Finset.univ.image (fun τ : K →+* ℂ => τ θ) = S := by
    ext r
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨τ, _, rfl⟩ := Finset.mem_image.mp h
      exact hmemS τ
    · have h' := (hroot r).mp h
      exact Finset.mem_image.mpr ⟨(pb.lift r h').toRingHom, Finset.mem_univ _, pb.lift_gen r h'⟩
  have hinjθ : ∀ τ τ' : K →+* ℂ, τ θ = τ' θ → τ = τ' := by
    intro τ τ' h
    have := pb.algHom_ext (f := τ.toRatAlgHom) (g := τ'.toRatAlgHom) h
    ext x
    exact DFunLike.congr_fun this x
  have hpoly : ∀ x : K, ∃ q : ℂ[X], Φ x = aeval T q ∧ ∀ τ : K →+* ℂ, τ x = q.eval (τ θ) := by
    intro x
    obtain ⟨h, -, hh⟩ := pb.exists_eq_aeval x
    refine ⟨h.map (algebraMap ℚ ℂ), ?_, fun τ => ?_⟩
    · rw [aeval_map_algebraMap, hh, show T = Φ.toRatAlgHom θ from rfl, aeval_algHom_apply]
      rfl
    · rw [eval_map_algebraMap, hh, show τ θ = τ.toRatAlgHom θ from rfl, aeval_algHom_apply]
      rfl
  let P : ℂ → Matrix (Fin g) (Fin g) ℂ := fun r => aeval T (Lagrange.basis S id r)
  have heig : ∀ r ∈ S, T * P r = r • P r := by
    intro r hr
    have h := congrArg (aeval T) (X_sub_C_mul_basis hr)
    simp only [map_mul, map_sub, aeval_X, aeval_C, hnodal, hfT, mul_zero] at h
    rw [sub_mul, sub_eq_zero, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul] at h
    exact h
  have hinjS : Set.InjOn (id : ℂ → ℂ) S := fun _ _ _ _ h => h
  refine ⟨fun τ => P (τ θ), fun τ => ?_, ?_, fun τ x => ?_, fun τ x => ?_⟩
  · show aeval T (Lagrange.basis S id (τ θ)) * P (τ θ) = P (τ θ)
    rw [aeval_mul_of_mul_eq (heig _ (hmemS τ))]
    have := Lagrange.eval_basis_self (v := id) hinjS (hmemS τ)
    simp only [id] at this
    rw [this, one_smul]
  · have hne : S.Nonempty := ⟨_, hmemS (IsAlgClosed.lift (R := ℚ) (M := ℂ) (S := K)).toRingHom⟩
    rw [← Finset.sum_image (f := P) (fun τ _ τ' _ h => hinjθ τ τ' h), himage]
    show ∑ r ∈ S, aeval T (Lagrange.basis S id r) = 1
    rw [← map_sum, Lagrange.sum_basis hinjS hne, map_one]
  · obtain ⟨q, hq, hτq⟩ := hpoly x
    rw [hq, aeval_mul_of_mul_eq (heig _ (hmemS τ)), hτq]
  · obtain ⟨q, hq, hτq⟩ := hpoly x
    show aeval T (Lagrange.basis S id (τ θ)) * Φ x = _
    rw [hq, ← map_mul, mul_comm, map_mul, aeval_mul_of_mul_eq (heig _ (hmemS τ)), hτq]
end GlobalTheory.UPel.HT.LieProj
