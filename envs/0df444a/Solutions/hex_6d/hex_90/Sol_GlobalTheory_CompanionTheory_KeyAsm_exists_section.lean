-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.KeyAsm.exists_section
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T16:40:16.59244+00:00
-- url     : https://prove2.me/submissions/5002a2fb-b6c3-4f1f-aabb-92436c0bf361

import Mathlib
import Definitions.hex_b8.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_DiscreteSeries_DiscreteSeriesCovers_EquivariantSections_EquivSection
import Definitions.hex_36.hex_9d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_InfChar
import Definitions.hex_bb.hex_d4.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_KFacts
import Definitions.hex_ab.hex_f3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_RregRep
import Definitions.hex_06.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KeyPropositionOfComponents
import Theorems.hex_d9.hex_ac.Thm_GlobalTheory_CompanionTheory_KeyAsm_starProjection_comm
import Theorems.hex_46.hex_0e.Thm_GlobalTheory_CompanionTheory_KeyAsm_exists_surjective
import Theorems.hex_d0.hex_bd.Thm_GlobalTheory_CompanionTheory_KeyAsm_toMK_mem
import Theorems.hex_2c.hex_42.Thm_GlobalTheory_CompanionTheory_KeyAsm_continuous_toMK
import Theorems.hex_b4.hex_fd.Thm_GlobalTheory_CompanionTheory_KeyAsm_rreg_toMK_mul
import Theorems.hex_84.hex_f0.Thm_GlobalTheory_CompanionTheory_KeyAsm_rreg_toMK_one
import Theorems.hex_be.hex_e0.Thm_GlobalTheory_CompanionTheory_KeyAsm_rreg_toMK_inv
import Theorems.hex_46.hex_b6.Thm_ReciprocityTheory_ChartRestriction_DS_S7_compactSpace_KG
import Theorems.hex_20.hex_f6.Thm_ReciprocityTheory_ChartRestriction_DS_rreg_isURepOn
import Theorems.hex_79.hex_16.Thm_ReciprocityTheory_ChartRestriction_DS_starProjection_comm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KeyAsm
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7 PositivityTheory.RgDs PositivityTheory.RgDs.K
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
variable {ε : Fin n → Bool}
variable {lam : Fin n → ℝ} {T : KType ε (lowK ε lam)} {Ψ : Matrix (Fin n) (Fin n) ℂ → (T.V →L[ℂ] T.V)}
namespace GlobalTheory.CompanionTheory.KeyAsm
theorem _root_.solution (hSec : EquivSection) (hRho : RhoRep) (hAct : ActEquiv) (hEx : Exhaust)
    (hP : IsPsiFor ε lam T Ψ) (S : Submodule ℂ (L2 ε)) [FiniteDimensional ℂ S] [S.HasOrthogonalProjection]
    (hle : S ≤ Hlam ε Ψ T.w) (hK : Formalism.MainNotions.S.IsKStableOn ε (rreg ε) S) :
    ∃ (m : ℕ) (s : S →ₗ[ℂ] AS T m), (∀ y, S.orthogonalProjectionOnto (actL T Ψ (s y)) = y) ∧
      ∀ k y, s (sigS S hK k y) = rhoA T m k (s y) := by
  let f : ∀ m, AS T m →ₗ[ℂ] S := fun m => S.orthogonalProjectionOnto.toLinearMap ∘ₗ actLin hP m
  obtain ⟨h1, h2, -⟩ := hEx n ε lam T Ψ hP
  have hall : ∀ y : S, ∃ (m : ℕ) (a : AS T m), f m a = y := by
    intro y
    have hy : (y : L2 ε) ∈ Hlam ε Ψ T.w := hle y.2
    let Gs : Submodule ℂ (L2 ε) :=
      (genSub (smE ε (rreg ε)) (datumV ε Ψ T.w)).map (smD ε (rreg ε)).subtype
    let R : Submodule ℂ S := Gs.map S.orthogonalProjectionOnto.toLinearMap
    have hRc : IsClosed (R : Set S) := Submodule.closed_of_finiteDimensional R
    have hy' : (y : L2 ε) ∈ closure (Gs : Set (L2 ε)) := hy
    have hm : S.orthogonalProjectionOnto (y : L2 ε) ∈ closure (R : Set S) :=
      map_mem_closure S.orthogonalProjectionOnto.continuous hy' fun x hx => ⟨x, hx, rfl⟩
    rw [hRc.closure_eq, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self] at hm
    obtain ⟨_, ⟨x, hx, rfl⟩, hxy⟩ := hm
    obtain ⟨m, a, ha⟩ := h1 x hx
    refine ⟨m, a, ?_⟩
    rw [← hxy]
    exact congrArg S.orthogonalProjectionOnto ha.symm
  have hmono : ∀ m m', m ≤ m' → ∀ a : AS T m, ∃ a' : AS T m', f m' a' = f m a := by
    intro m m' hm a
    obtain ⟨a', h⟩ := h2 m m' hm a
    exact ⟨a', congrArg S.orthogonalProjectionOnto h⟩
  obtain ⟨m, hm⟩ := exists_surjective f hall hmono
  have := compactSpace_KG ε
  obtain ⟨r1, r2, r3, r4, r5⟩ := hRho n ε (lowK ε lam) T m
  let ρl : KG ε → (AS T m →ₗ[ℂ] AS T m) := fun k =>
    { toFun := rhoA T m k, map_add' := r3 k, map_smul' := r4 k }
  let ρ : KG ε → (AS T m →L[ℂ] AS T m) := fun k => LinearMap.toContinuousLinearMap (ρl k)
  have hρ1 : ρ 1 = 1 := ContinuousLinearMap.ext r1
  have hρ2 : ∀ g h, ρ (g * h) = ρ g ∘L ρ h := fun g h => ContinuousLinearMap.ext (r2 g h)
  have hρ3 : Continuous ρ := continuous_clm_apply.2 r5
  have hσ1 : sigS S hK 1 = 1 := by
    refine ContinuousLinearMap.ext fun y => Subtype.ext ?_
    show rreg ε (toMK (1 : KG ε)) y = y
    rw [rreg_toMK_one]
    rfl
  have hσ2 : ∀ g h, sigS S hK (g * h) = sigS S hK g ∘L sigS S hK h := by
    intro g h
    refine ContinuousLinearMap.ext fun y => Subtype.ext ?_
    show rreg ε (toMK (g * h)) y = rreg ε (toMK g) (rreg ε (toMK h) y)
    rw [rreg_toMK_mul]
    rfl
  have hσ3 : ∀ y, Continuous fun g => sigS S hK g y := by
    intro y
    refine Continuous.subtype_mk ?_ _
    exact ((rreg_isURepOn ε).2.2 (y : L2 ε)).comp_continuous continuous_toMK toMK_mem
  have heq : ∀ g a, f m (ρ g a) = sigS S hK g (f m a) := by
    intro k a
    refine Subtype.ext ?_
    show (S.starProjection (actL T Ψ (rhoA T m k a))) =
      rreg ε (toMK k) (S.starProjection (actL T Ψ a))
    rw [← hAct n ε lam T Ψ m hP k a]
    exact starProjection_comm S _ (rreg ε (toMK k⁻¹)) ((rreg_isURepOn ε).2.1 _ (toMK_mem k))
      (rreg_toMK_inv k) (hK _ k.2) (hK _ (k⁻¹).2) _
  obtain ⟨s, hs1, hs2⟩ := hSec (KG ε) (AS T m) S ρ (sigS S hK) hρ1 hρ2 hρ3 hσ1 hσ2 hσ3 (f m) hm heq
  exact ⟨m, s, hs1, hs2⟩
end GlobalTheory.CompanionTheory.KeyAsm
