-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.CPoint.EvalFrame.values_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:52:48.551517+00:00
-- url     : https://prove2.me/submissions/a7311c21-a7f7-43db-8295-886a1cab6a0a

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GermSys
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_5f.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeAt
import Definitions.hex_03.hex_89.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SumEmbeddingDualInt
import Definitions.hex_8e.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ReduceLatticeCoordsToResidue
import Theorems.hex_c4.hex_31.Thm_GlobalTheory_CompanionTheory_Ar_Flat_CPoint_EvalFrame_comb_smul
import Theorems.hex_25.hex_19.Thm_GlobalTheory_CompanionTheory_Ar_Flat_CPoint_EvalFrame_comb_sum
import Theorems.hex_6a.hex_92.Thm_GlobalTheory_CompanionTheory_Ar_Flat_CPoint_EvalFrame_comb_single
import Theorems.hex_14.hex_8d.Thm_GlobalTheory_CompanionTheory_Ar_Flat_CPoint_EvalFrame_psi_sum
import Theorems.hex_9d.hex_c5.Thm_GlobalTheory_CompanionTheory_Ar_Flat_CPoint_EvalFrame_eigProj_comb_mem
import Theorems.hex_3f.hex_8b.Thm_GlobalTheory_CompanionTheory_Ar_Flat_CPoint_EvalFrame_tied_eigProj
import Theorems.hex_c1.hex_1a.Thm_GlobalTheory_CompanionTheory_Ar_HT_EigDim_trace_eigProj
import Theorems.hex_b0.hex_0b.Thm_GlobalTheory_CompanionTheory_Ar_HT_LatBasic_eigProj_mem
import Theorems.hex_fe.hex_12.Thm_GlobalTheory_CompanionTheory_Ar_HT_LatBasic_eigProj_of_mem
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.CPoint GlobalTheory.CompanionTheory.Ar.Flat.CPoint.EvalFrame
namespace GlobalTheory.CompanionTheory.Ar.Flat.CPoint.EvalFrame
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] (Ω Vs C : Type) [Field Ω] [CharZero Ω] [AddCommGroup Vs] [Module Ω Vs]
    [FiniteDimensional Ω Vs] [Field C] [CharZero C] (ρ : 𝓞 E →+* Module.End Ω Vs) (R' : Subring Ω) (g n : ℕ)
    (ℓ : Fin g → Vs) (ψ : R' →+* C) (ρC : 𝓞 E →+* Module.End C (Fin g → C)) (σ : E →+* Ω) (σC : E →+* C)
    (b : Fin n → Vs) (x : Fin n → Fin g → R'),
    LinearIndependent Ω ℓ → Submodule.span Ω (Set.range ℓ) = ⊤ →
    (∀ a i, ρ a (ℓ i) ∈ Submodule.span R' (Set.range ℓ)) → Tied ℓ ψ ρ ρC →
    (∀ e : E, ∃ h : σ e ∈ R', ψ ⟨σ e, h⟩ = σC e) →
    (∀ i, b i = comb ℓ (x i)) → LinearIndependent Ω b →
    Submodule.span R' (Set.range b) = HT.eigSub ρ σ (Submodule.span R' (Set.range ℓ)) →
    Module.finrank Ω (HT.eigSp ρ σ) = n →
    LinearIndependent C (fun i k => ψ (x i k)) ∧
      Submodule.span C (Set.range fun i k => ψ (x i k)) = HT.eigSp ρC σC := by
  intro E _ _ Ω Vs C _ _ _ _ _ _ _ ρ R' g n ℓ ψ ρC σ σC b x hl hsp hst ht hσ hb _ hbs hn
  have hσ' : ∀ e : E, σ e ∈ R' := fun e => (hσ e).choose

  have hproj : ∀ k, ∃ c : Fin n → R', HT.eigProj ρ σ (ℓ k) = comb ℓ (∑ i, c i • x i) := by
    intro k
    have hm : HT.eigProj ρ σ (ℓ k) ∈ HT.eigSub ρ σ (Submodule.span R' (Set.range ℓ)) := by
      refine ⟨?_, HT.LatBasic.eigProj_mem ρ σ _⟩
      have := eigProj_comb_mem (ρ := ρ) (σ := σ) hst hσ' (Pi.single k (1 : R'))
      rwa [comb_single] at this
    rw [← hbs] at hm
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun R').mp hm
    refine ⟨c, ?_⟩
    rw [comb_sum, ← hc]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hb i]
    rfl
  choose c hc using hproj

  have hC : ∀ k, HT.eigProj ρC σC (Pi.single k 1) = ∑ i, ψ (c k i) • fun j => ψ (x i j) := by
    intro k
    have h1 : HT.eigProj ρ σ (comb ℓ (Pi.single k (1 : R'))) = comb ℓ (∑ i, c k i • x i) := by
      rw [comb_single, hc]
    have h2 := tied_eigProj hl hst ht hσ h1
    have h3 : (fun i => ψ ((Pi.single k (1 : R') : Fin g → R') i)) = Pi.single k (1 : C) := by
      funext i
      by_cases h : i = k
      · subst h; simp
      · simp [Pi.single_eq_of_ne h]
    rw [h3, psi_sum] at h2
    exact h2

  have hmem : ∀ i, (fun k => ψ (x i k)) ∈ HT.eigSp ρC σC := by
    intro i
    have hbi : b i ∈ HT.eigSp ρ σ := by
      have : b i ∈ HT.eigSub ρ σ (Submodule.span R' (Set.range ℓ)) := by
        rw [← hbs]
        exact Submodule.subset_span ⟨i, rfl⟩
      exact this.2
    unfold HT.eigSp at hbi ⊢
    rw [Submodule.mem_iInf] at hbi ⊢
    intro a
    have ha := hbi a
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at ha
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
    have h1 : ρ a (comb ℓ (x i)) = comb ℓ ((⟨σ (a : E), hσ' _⟩ : R') • x i) := by
      rw [comb_smul, ← hb i, ha]
      rfl
    rw [ht a (x i) _ h1]
    funext j
    have h2 : ψ ⟨σ (a : E), hσ' _⟩ = σC (a : E) := (hσ (a : E)).choose_spec
    simp [h2]
  have hspan : Submodule.span C (Set.range fun i k => ψ (x i k)) = HT.eigSp ρC σC := by
    refine le_antisymm (Submodule.span_le.mpr ?_) fun v hv => ?_
    · rintro _ ⟨i, rfl⟩
      exact hmem i
    · rw [← HT.LatBasic.eigProj_of_mem hv]
      have hv' : v = ∑ k, v k • (Pi.single k (1 : C) : Fin g → C) := by
        funext j
        simp [Finset.sum_apply, Pi.single_apply]
      rw [hv', map_sum]
      refine Submodule.sum_mem _ fun k _ => ?_
      rw [map_smul, hC]
      refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ => ?_)
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

  let B : Module.Basis (Fin g) Ω Vs := Module.Basis.mk hl hsp.ge
  have hB : ∀ k, B k = ℓ k := fun k => Module.Basis.mk_apply hl hsp.ge k
  have hrepr : ∀ (y : Fin g → R') (j : Fin g), B.repr (comb ℓ y) j = (y j : Ω) := by
    intro y j
    have : comb ℓ y = ∑ i, (y i : Ω) • B i := by
      unfold comb
      exact Finset.sum_congr rfl fun i _ => by rw [hB]
    rw [this, map_sum, Finsupp.finset_sum_apply]
    simp [Finsupp.single_apply]
  have htrΩ : (∑ k, ((∑ i, c k i • x i) k : R') : R') = (n : R') := by
    apply Subtype.ext
    have h1 := HT.EigDim.trace_eigProj ρ σ
    rw [LinearMap.trace_eq_matrix_trace Ω B, Matrix.trace, hn] at h1
    push_cast
    rw [← h1]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, hB, hc, hrepr]
  have htrC : (Module.finrank C (HT.eigSp ρC σC) : C) = (n : C) := by
    have h1 := HT.EigDim.trace_eigProj ρC σC
    rw [LinearMap.trace_eq_matrix_trace C (Pi.basisFun C (Fin g)), Matrix.trace] at h1
    rw [← h1, ← map_natCast ψ n, ← htrΩ, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_apply, hC]
    simp [Finset.sum_apply, map_sum]
  have hfr : Module.finrank C (HT.eigSp ρC σC) = n := by exact_mod_cast htrC
  refine ⟨?_, hspan⟩
  rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, hspan, hfr, Fintype.card_fin]
end GlobalTheory.CompanionTheory.Ar.Flat.CPoint.EvalFrame
