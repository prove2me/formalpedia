-- Prove2me | solution 1 for PI.ProdFormulaE.ROpen.isOpen_R
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T23:36:53.849723+00:00
-- url     : https://prove2.me/submissions/e279dfa3-84f9-4039-95f1-c53c5e633501

import Mathlib
import Definitions.hex_a1.hex_92.Def_Formalism_PeriodIntegrals_ProdFormulaE
import Definitions.hex_62.hex_c4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ProductFormulaHaar_IsOpenAddSubgroup
import Theorems.hex_bf.hex_2e.Thm_PI_ProdFormulaE_ROpen_isOpen_addSubgroup
import Theorems.hex_fb.hex_4a.Thm_PI_ProdFormulaE_ROpen_isOpen_integer
import Theorems.hex_da.hex_ee.Thm_PI_ProdFormulaE_ROpen_isOpen_O
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks



set_option autoImplicit false
noncomputable section
open ValuativeRel
open PI PI.ProdFormulaE PI.ProdFormulaE.ROpen
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E]
namespace PI.ProdFormulaE.ROpen
theorem _root_.solution [MeasurableSpace E] (M : Formalism.MainNotions.S.Loc.Model F E) : IsOpen (M.R : Set E) := by
  classical
  haveI := M.L.top
  haveI : ContinuousAdd E := by
    first
      | exact IsModuleTopology.toContinuousAdd F E
      | exact inferInstance
  rcases hs : M.split with _ | g
  · have hR : M.R = M.L.O := by
      simp only [Formalism.MainNotions.S.Loc.Model.R, hs]
    rw [hR]
    exact isOpen_O M.L
  · have hq0 : ((g.q : 𝒪[F]) : F) ≠ 0 := by
      intro h
      exact g.q_irr.ne_zero (Subtype.ext h)
    have he : Continuous g.e := IsModuleTopology.continuous_of_linearMap g.e.toLinearMap
    have hV : IsOpen ((fun c : F => c * ((g.q : 𝒪[F]) : F)⁻¹) ⁻¹' (𝒪[F] : Set F)) :=
      (continuous_id.mul continuous_const).isOpen_preimage _ isOpen_integer
    have hU : IsOpen (g.e ⁻¹' (((fun c : F => c * ((g.q : 𝒪[F]) : F)⁻¹) ⁻¹' (𝒪[F] : Set F)) ×ˢ
        ((fun c : F => c * ((g.q : 𝒪[F]) : F)⁻¹) ⁻¹' (𝒪[F] : Set F)))) :=
      he.isOpen_preimage _ (hV.prod hV)
    refine isOpen_addSubgroup M.R.toAddSubgroup _ hU ?_ ?_
    · simp
    · intro x hx
      obtain ⟨h1, h2⟩ := hx
      simp only [Set.mem_preimage] at h1 h2
      have m1 : (g.e x).1 ∈ 𝒪[F] := by
        have : (g.e x).1 = (g.e x).1 * ((g.q : 𝒪[F]) : F)⁻¹ * ((g.q : 𝒪[F]) : F) := by
          rw [mul_assoc, inv_mul_cancel₀ hq0, mul_one]
        rw [this]
        exact Subring.mul_mem _ h1 (g.q).2
      have m2 : (g.e x).2 ∈ 𝒪[F] := by
        have : (g.e x).2 = (g.e x).2 * ((g.q : 𝒪[F]) : F)⁻¹ * ((g.q : 𝒪[F]) : F) := by
          rw [mul_assoc, inv_mul_cancel₀ hq0, mul_one]
        rw [this]
        exact Subring.mul_mem _ h2 (g.q).2
      have z1 : (⟨(g.e x).1, m1⟩ : 𝒪[F]) ∈ Ideal.span {g.q} := by
        rw [Ideal.mem_span_singleton']
        exact ⟨⟨_, h1⟩, Subtype.ext (by
          show (g.e x).1 * ((g.q : 𝒪[F]) : F)⁻¹ * ((g.q : 𝒪[F]) : F) = (g.e x).1
          rw [mul_assoc, inv_mul_cancel₀ hq0, mul_one])⟩
      have z2 : (⟨(g.e x).2, m2⟩ : 𝒪[F]) ∈ Ideal.span {g.q} := by
        rw [Ideal.mem_span_singleton']
        exact ⟨⟨_, h2⟩, Subtype.ext (by
          show (g.e x).2 * ((g.q : 𝒪[F]) : F)⁻¹ * ((g.q : 𝒪[F]) : F) = (g.e x).2
          rw [mul_assoc, inv_mul_cancel₀ hq0, mul_one])⟩
      show x ∈ (M.R : Set E)
      simp only [Formalism.MainNotions.S.Loc.Model.R, hs]
      rw [SetLike.mem_coe, Subring.mem_comap, Subring.mem_map]
      refine ⟨(⟨(g.e x).1, m1⟩, ⟨(g.e x).2, m2⟩), ?_, rfl⟩
      show _ = _
      show Ideal.Quotient.mk (Ideal.span {g.q}) (⟨(g.e x).1, m1⟩ : 𝒪[F]) =
        Ideal.Quotient.mk (Ideal.span {g.q}) (⟨(g.e x).2, m2⟩ : 𝒪[F])
      rw [(Ideal.Quotient.eq_zero_iff_mem).2 z1, (Ideal.Quotient.eq_zero_iff_mem).2 z2]
end PI.ProdFormulaE.ROpen
