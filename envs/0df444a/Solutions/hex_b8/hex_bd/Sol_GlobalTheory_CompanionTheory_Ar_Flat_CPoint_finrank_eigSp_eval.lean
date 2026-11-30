-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.CPoint.finrank_eigSp_eval
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:41:28.959444+00:00
-- url     : https://prove2.me/submissions/32963b09-af76-4afb-8f34-30512f973356

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GermSys
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_5f.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeAt
import Definitions.hex_05.hex_56.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ReduceLatticeActionToResidue
import Theorems.hex_c1.hex_cc.Thm_GlobalTheory_CompanionTheory_Ar_Flat_CPoint_trace_eigProj
import Theorems.hex_8c.hex_70.Thm_GlobalTheory_CompanionTheory_Ar_Flat_CPoint_trace_eigProj_eq_sum
import Theorems.hex_02.hex_d9.Thm_GlobalTheory_CompanionTheory_Ar_Flat_CPoint_comb_single
import Theorems.hex_49.hex_03.Thm_GlobalTheory_CompanionTheory_Ar_Flat_CPoint_exists_comb
import Theorems.hex_f0.hex_e8.Thm_GlobalTheory_CompanionTheory_Ar_Flat_CPoint_trace_of_comb
import Theorems.hex_4d.hex_99.Thm_GlobalTheory_CompanionTheory_Ar_Flat_CPoint_trace_of_cols
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.CompanionTheory.Ar.Flat.CPoint
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.CPoint
namespace GlobalTheory.CompanionTheory.Ar.Flat.CPoint
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] (Ω Vs C : Type) [Field Ω] [CharZero Ω] [AddCommGroup Vs] [Module Ω Vs]
    [FiniteDimensional Ω Vs] [Field C] [CharZero C] (ρ : 𝓞 E →+* Module.End Ω Vs) (R' : Subring Ω) (g : ℕ)
    (ℓ : Fin g → Vs) (ψ : R' →+* C) (ρC : 𝓞 E →+* Module.End C (Fin g → C)) (σ : E →+* Ω) (σC : E →+* C),
    LinearIndependent Ω ℓ → Submodule.span Ω (Set.range ℓ) = ⊤ →
    (∀ a i, ρ a (ℓ i) ∈ Submodule.span R' (Set.range ℓ)) → Tied ℓ ψ ρ ρC →
    (∀ e : E, ∃ h : σ e ∈ R', ψ ⟨σ e, h⟩ = σC e) →
    Module.finrank C (HT.eigSp ρC σC) = Module.finrank Ω (HT.eigSp ρ σ) := by
  intro E _ _ Ω Vs C _ _ _ _ _ _ _ ρ R' g ℓ ψ ρC σ σC hl hs hst hT hσ
  classical
  choose M hM using fun (a : 𝓞 E) (j : Fin g) => exists_comb (hst a j)
  have hC : ∀ a j, ρC a (Pi.single j 1) = fun i => ψ (M a j i) := by
    intro a j
    have := hT a (Pi.single j 1) (M a j) (by rw [comb_single]; exact hM a j)
    rw [← this]
    congr 1
    ext i
    by_cases h : i = j
    · subst h; simp
    · simp [Pi.single_apply, h]
  have tΩ : ∀ a, LinearMap.trace Ω Vs (ρ a) = ((∑ j, M a j j : R') : Ω) :=
    fun a => trace_of_comb hl hs (ρ a) (M a) (hM a)
  have tC : ∀ a, LinearMap.trace C (Fin g → C) (ρC a) = ψ (∑ j, M a j j) := by
    intro a
    rw [trace_of_cols (ρC a) (fun j i => ψ (M a j i)) (hC a), map_sum]
  set T : R' := ∑ k, ⟨σ (HT.dualInt E k), (hσ _).1⟩ * ∑ j, M (RingOfIntegers.basis E k) j j with hTdef
  have h1 : (Module.finrank Ω (HT.eigSp ρ σ) : Ω) = (T : Ω) := by
    rw [← trace_eigProj, trace_eigProj_eq_sum, hTdef]
    push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [tΩ]
    push_cast
    rfl
  have h2 : T = (Module.finrank Ω (HT.eigSp ρ σ) : R') := by
    apply Subtype.ext
    rw [← h1]
    simp
  have h3 : (Module.finrank C (HT.eigSp ρC σC) : C) = ψ T := by
    rw [← trace_eigProj, trace_eigProj_eq_sum, hTdef, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [tC, map_mul]
    congr 1
    exact ((hσ _).2).symm
  rw [h2, map_natCast] at h3
  exact_mod_cast h3
end GlobalTheory.CompanionTheory.Ar.Flat.CPoint
