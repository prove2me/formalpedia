-- Prove2me | solution 1 for PositivityTheory.Xgn.A_flatten_many.locFree_of_minor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:46:30.227548+00:00
-- url     : https://prove2.me/submissions/fcc1a9ab-ec03-4d91-9513-72070bc86c8d

import Mathlib
import Definitions.hex_88.hex_8c.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsLatticeFamily
import Definitions.hex_53.hex_d7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_BundleChernComparison
import Definitions.hex_49.hex_fd.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XChartNoethFrac
import Definitions.hex_34.hex_01.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XCoherentGens
import Definitions.hex_15.hex_43.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_X_join_model
import Definitions.hex_07.hex_d8.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XFlattenMany
import Theorems.hex_5e.hex_37.Thm_PositivityTheory_Xgn_A_flatten_many_mem_span
import Theorems.hex_f3.hex_80.Thm_PositivityTheory_Xgn_A_flatten_many_smul_mem_span
import Theorems.hex_9d.hex_58.Thm_PositivityTheory_Xgn_A_flatten_many_spanOver_le_combs
import Theorems.hex_9f.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PFContracted_key_d10b44fcabab
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



set_option autoImplicit false
open MvPolynomial GlobalTheory.CompanionTheory.Ar.Num GroundTheory.Heights₂.Heights.NumbersDVR
open ReciprocityTheory.ChartRestriction.G.Geo (ChartBundle chartRing)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg mcIdeal chartMon joinCoord bcCoord pullDeg restrictChart fnField ck rootNum SameGeneric LatLE IsPull IsPullBC)
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.A_flatten_many
variable {O : Type} [CommRing O] {Ω : Type} [Field Ω] [Algebra O Ω]
variable {V : Type} [AddCommGroup V] [Module Ω V]
namespace PositivityTheory.Xgn.A_flatten_many
theorem _root_.solution (R R₀ : Subalgebra O Ω) (h : R₀ ≤ R) {N M : ℕ} (B : Module.Basis (Fin N) Ω V)
    (v : Fin M → V) (p : Ω) (hp : p ≠ 0) (I : Fin N → Fin M) (hI : B.det (v ∘ I) ≠ 0)
    (hJ : ∀ J : Fin N → Fin M, B.det (v ∘ J) / B.det (v ∘ I) ∈ R) :
    LocFree R N (spanOver R (spanOver R₀ (Set.range fun l => p • v l) : Set V)) := by
  classical
  obtain ⟨hli, hsp⟩ := (B.is_basis_iff_det (v := v ∘ I)).2 (Ne.isUnit hI)
  let C := Module.Basis.mk hli hsp.ge
  have hC : ∀ q, C q = v (I q) := fun q => Module.Basis.mk_apply hli hsp.ge q
  have hco : ∀ l q, C.repr (v l) q ∈ R := by
    intro l q
    have h1 := LinearMap.congr_fun (B.det_smul_mk_coord_eq_det_update hli hsp.ge q) (v l)
    have h2 : B.det (v ∘ I) * C.repr (v l) q = B.det (v ∘ Function.update I q l) := by
      rw [Function.comp_update]
      exact h1
    have h3 : C.repr (v l) q = B.det (v ∘ Function.update I q l) / B.det (v ∘ I) := by
      rw [eq_div_iff hI, mul_comm, h2]
    rw [h3]
    exact hJ _
  let b : Fin N → V := fun q => p • v (I q)
  have hb : b = ⇑(C.unitsSMul fun _ => Units.mk0 p hp) := by
    funext q
    rw [Module.Basis.unitsSMul_apply, hC]
    rfl
  have key : spanOver R (spanOver R₀ (Set.range fun l => p • v l) : Set V) = combs R b := by
    apply le_antisymm
    · refine spanOver_le_combs R R le_rfl b _ fun e he => ?_
      refine spanOver_le_combs R R₀ h b _ ?_ he
      rintro _ ⟨l, rfl⟩
      refine ⟨fun q => C.repr (v l) q, hco l, ?_⟩
      have e1 := C.sum_repr (v l)
      simp only [b]
      conv_lhs => rw [← e1]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [hC, smul_comm]
    · rintro _ ⟨a, ha, rfl⟩
      refine sum_mem fun q _ => mem_span R ?_ (ha q)
      have := mem_span R₀ (S := Set.range fun l => p • v l) ⟨I q, rfl⟩ (one_mem R₀)
      rwa [one_smul] at this
  refine ⟨fun a ha e he => smul_mem_span R _ ha he, 1, fun _ => 1, fun _ => 1, fun _ => one_mem _,
    fun _ => one_mem _, by simp, fun _ => ⟨b, ?_, ?_, fun e => ?_⟩⟩
  · rw [hb]; exact Module.Basis.linearIndependent _
  · rw [hb]; exact Module.Basis.span_eq _
  · rw [key]
    simp only [one_pow, one_smul, one_mul, exists_const]
    rfl
end PositivityTheory.Xgn.A_flatten_many
