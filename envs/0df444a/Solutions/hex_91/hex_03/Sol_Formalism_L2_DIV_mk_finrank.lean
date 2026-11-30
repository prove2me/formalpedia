-- Prove2me | solution 1 for Formalism.L2.DIV.mk_finrank
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T08:09:42.729109+00:00
-- url     : https://prove2.me/submissions/fff29048-9de4-4464-9306-06185fc7b963

import Definitions.hex_bd.hex_02.Def_Formalism_LocalRingCardinality_MinkMEqMinkowskiNumber
import Definitions.hex_b8.hex_eb.Def_Formalism_LocalToGlobal_Divisibility_DefGroup
import Definitions.hex_ff.hex_51.Def_Formalism_LocalToGlobal_Divisibility_DefGroupLemmas
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_26.hex_81.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsApprox
import Definitions.hex_3b.hex_a3.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsDual
import Definitions.hex_6a.hex_2c.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsEasy
import Definitions.hex_53.hex_7d.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsEquiv
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_ab.hex_e5.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsScale
import Definitions.hex_ed.hex_b1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsSpan
import Definitions.hex_5e.hex_1a.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_LevelSubgroupFiniteAdelicStandard
import Definitions.hex_8e.hex_04.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Stabstd
import Definitions.hex_17.hex_37.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Stdform
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Mathlib.Tactic
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
set_option maxHeartbeats 1000000

section
open Formalism Formalism.L2 Formalism.L2.DIV
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.L2.Herm
open scoped TensorProduct

theorem aux_mk_isLattice {E : Type} [Field E] [NumberField E] {n : ℕ} (Λ : Submodule (𝓞 E) (Fin n → E))
    (hΛ : Submodule.IsLattice E Λ) : Submodule.IsLattice ℚ (Λ.restrictScalars ℤ : Submodule ℤ (Fin n → E)) := by
  refine ⟨?_, ?_⟩
  · have hfin : Module.Finite (𝓞 E) Λ := Module.Finite.iff_fg.mpr hΛ.fg
    have : Module.Finite ℤ Λ := Module.Finite.trans (𝓞 E) Λ
    exact Module.Finite.iff_fg.mp this
  · set W : Submodule ℚ (Fin n → E) := Submodule.span ℚ ((Λ.restrictScalars ℤ : Submodule ℤ (Fin n → E)) : Set (Fin n → E)) with hW
    have hO : ∀ (r : 𝓞 E), ∀ w ∈ W, r • w ∈ W := by
      intro r w hw
      induction hw using Submodule.span_induction with
      | mem x hx => exact Submodule.subset_span (Λ.smul_mem r hx)
      | zero => rw [smul_zero]; exact zero_mem _
      | add x y _ _ hx hy => rw [smul_add]; exact add_mem hx hy
      | smul q x _ hx => rw [smul_comm]; exact Submodule.smul_mem _ _ hx
    have hE : ∀ (e : E), ∀ w ∈ W, e • w ∈ W := by
      intro e w hw
      have halg : IsAlgebraic ℤ e := (IsFractionRing.isAlgebraic_iff ℤ ℚ E).mpr (Algebra.IsAlgebraic.isAlgebraic e)
      obtain ⟨y, hy0, hy⟩ := halg.exists_integral_multiple
      set a : 𝓞 E := ⟨y • e, hy⟩ with ha
      have h1 : a • w ∈ W := hO a w hw
      have hyq : (y : ℚ) ≠ 0 := by exact_mod_cast hy0
      have h2 : e • w = (y : ℚ)⁻¹ • (a • w) := by
        have h3 : a • w = (y : ℚ) • (e • w) := by
          have : a • w = (y • e) • w := (algebraMap_smul E a w).symm
          rw [this, Int.cast_smul_eq_zsmul, smul_assoc]
        rw [h3, inv_smul_smul₀ hyq]
      rw [h2]; exact Submodule.smul_mem _ _ h1
    rw [eq_top_iff]
    intro v _
    have : v ∈ Submodule.span E (Λ : Set (Fin n → E)) := by rw [hΛ.span_eq_top]; exact Submodule.mem_top
    have key : ∀ u ∈ Submodule.span E (Λ : Set (Fin n → E)), u ∈ W := by
      intro u hu
      induction hu using Submodule.span_induction with
      | mem x hx => exact Submodule.subset_span hx
      | zero => exact zero_mem _
      | add x y _ _ hx hy => exact add_mem hx hy
      | smul e x _ hx => exact hE e x hx
    exact key v this
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.L2.Herm
open scoped TensorProduct
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
theorem _root_.solution (Λ : Submodule (𝓞 E) (Fin n → E)) (hΛ : Submodule.IsLattice E Λ) :
    Module.finrank ℤ (Λ.restrictScalars ℤ : Submodule ℤ (Fin n → E)) = Module.finrank ℚ E * n  := by
  have h := aux_mk_isLattice Λ hΛ
  have hr : Module.finrank ℤ (Λ.restrictScalars ℤ : Submodule ℤ (Fin n → E)) = Module.finrank ℚ (Fin n → E) := by
    have hfin : Module.Finite ℤ (Λ.restrictScalars ℤ : Submodule ℤ (Fin n → E)) := Module.Finite.iff_fg.mpr h.fg
    have htf : Module.IsTorsionFree ℤ (Λ.restrictScalars ℤ : Submodule ℤ (Fin n → E)) := by infer_instance
    have h2 := Submodule.IsLattice.rank' ℚ (Λ.restrictScalars ℤ : Submodule ℤ (Fin n → E))
    exact congrArg Cardinal.toNat h2
  rw [hr, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]

