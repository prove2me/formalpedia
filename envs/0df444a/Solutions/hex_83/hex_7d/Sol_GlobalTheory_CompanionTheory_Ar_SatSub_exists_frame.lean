-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.SatSub.exists_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:59:43.821614+00:00
-- url     : https://prove2.me/submissions/d7593b3c-2a7e-4c18-a72e-e3710b1c33b0

import Mathlib
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_f2.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FrameOpenNeighbourhoodStatement
import Definitions.hex_57.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoherentLatticeClosureStatement
import Definitions.hex_df.hex_21.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtLocalOrderFractionStatement
import Definitions.hex_a5.hex_68.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeSubQuotientSplit
import Theorems.hex_57.hex_fa.Thm_GlobalTheory_CompanionTheory_Ar_SatSub_exists_basis_of_isCompl
import Theorems.hex_86.hex_e6.Thm_GlobalTheory_CompanionTheory_Ar_SatSub_eq_zero_of_mem
import Theorems.hex_df.hex_d3.Thm_GlobalTheory_CompanionTheory_Ar_SatSub_range_cat
import Theorems.hex_fc.hex_67.Thm_GlobalTheory_CompanionTheory_Ar_SatSub_span_cat
import Theorems.hex_39.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_IsCtrOf_comp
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
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar NumberField
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SatSub
open Submodule Module
variable {Ω : Type} [Field Ω] {E : Type} [AddCommGroup E] [Module Ω E]
namespace GlobalTheory.CompanionTheory.Ar.SatSub
theorem _root_.solution (R : Subring Ω) [IsLocalRing R] {V W : Submodule Ω E} (hVW : V ≤ W) (P : Submodule R E)
    {g s : ℕ} (b : Fin g → E) (hb : LinearIndependent Ω b) (hbW : span Ω (Set.range b) = W)
    (hP : P = span R (Set.range b)) (c : Fin s → E ⧸ V) (hc : LinearIndependent Ω c)
    (hPc : P.map (V.mkQ.restrictScalars R) = span R (Set.range c)) :
    ∃ (k : ℕ) (e : Fin s → E) (n : Fin k → E), LinearIndependent Ω (cat e n) ∧
      P = span R (Set.range e) ⊔ span R (Set.range n) ∧ (LinearIndependent Ω fun i => V.mkQ (e i)) ∧
      (∀ j, n j ∈ V) ∧ span Ω (Set.range n) = V := by
  have hinj : Function.Injective fun r : R => r • (1 : Ω) := fun x y h => by
    simpa [Subring.smul_def] using h

  have hlift : ∀ i, ∃ x ∈ P, V.mkQ x = c i := fun i => by
    have h : c i ∈ P.map (V.mkQ.restrictScalars R) := by
      rw [hPc]; exact subset_span ⟨i, rfl⟩
    obtain ⟨x, hx, e⟩ := h
    exact ⟨x, hx, e⟩
  choose e heP hec using hlift
  have hc' : LinearIndependent Ω fun i => V.mkQ (e i) := by simpa only [hec] using hc
  set Q := span R (Set.range e) with hQ
  set N := P ⊓ V.restrictScalars R with hN
  have hQP : Q ≤ P := span_le.2 (by rintro _ ⟨i, rfl⟩; exact heP i)
  have hdec : ∀ x ∈ P, ∃ y ∈ Q, ∃ z ∈ N, y + z = x := fun x hx => by
    have h : V.mkQ x ∈ span R (Set.range c) := by
      rw [← hPc]; exact ⟨x, hx, rfl⟩
    obtain ⟨a, ha⟩ := (mem_span_range_iff_exists_fun R).1 h
    have hy : ∑ i, a i • e i ∈ Q := sum_mem fun i _ => Q.smul_mem _ (subset_span ⟨i, rfl⟩)
    refine ⟨_, hy, x - ∑ i, a i • e i, ⟨P.sub_mem hx (hQP hy), ?_⟩, by abel⟩
    change x - ∑ i, a i • e i ∈ V
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, ← ha, map_sum]
    simp [hec, Subring.smul_def]
  have hdisj : ∀ x, x ∈ Q → x ∈ N → x = 0 := fun x hx hxN =>
    eq_zero_of_mem hc' (span_le_restrictScalars R Ω _ hx) hxN.2

  have hbR : LinearIndependent R b := hb.restrict_scalars hinj
  have hfree : Module.Free R P := by
    subst hP; exact Module.Free.of_basis (Module.Basis.span hbR)
  have hfin : Module.Finite R P := by
    subst hP; exact Module.Finite.span_of_finite R (Set.finite_range b)
  have hcompl : IsCompl (N.comap P.subtype) (Q.comap P.subtype) := by
    constructor
    · rw [Submodule.disjoint_def]
      intro x h1 h2
      exact Subtype.ext (hdisj _ h2 h1)
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      obtain ⟨y, hy, z, hz, e⟩ := hdec x x.2
      refine mem_sup.2 ⟨⟨z, hz.1⟩, hz, ⟨y, hQP hy⟩, hy, Subtype.ext ?_⟩
      simpa [add_comm] using e
  obtain ⟨k, ⟨β⟩⟩ := exists_basis_of_isCompl R _ _ hcompl
  let φ : (N.comap P.subtype) →ₗ[R] E := P.subtype ∘ₗ (N.comap P.subtype).subtype
  have hφ : Function.Injective φ := fun x y h => Subtype.ext (Subtype.ext h)
  have hφr : LinearMap.range φ = N := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩; exact y.2
    · intro h; exact ⟨⟨⟨x, h.1⟩, h⟩, rfl⟩
  let n : Fin k → E := fun j => φ (β j)
  have hnN : span R (Set.range n) = N := by
    have h : Set.range n = φ '' Set.range β := by
      rw [← Set.range_comp]; rfl
    rw [h, ← Submodule.map_span, β.span_eq, Submodule.map_top, hφr]
  have hnR : LinearIndependent R n := β.linearIndependent.map' φ (LinearMap.ker_eq_bot.2 hφ)
  have hnV : ∀ j, n j ∈ V := fun j => by
    have h : n j ∈ N := by rw [← hφr]; exact ⟨_, rfl⟩
    exact h.2
  have hPsup : P = Q ⊔ span R (Set.range n) := by
    rw [hnN]
    refine le_antisymm (fun x hx => ?_) (sup_le hQP inf_le_left)
    obtain ⟨y, hy, z, hz, rfl⟩ := hdec x hx
    exact add_mem (mem_sup_left hy) (mem_sup_right hz)

  have heR : LinearIndependent R e := by
    have h : LinearIndependent R ((V.mkQ.restrictScalars R) ∘ e) := hc'.restrict_scalars hinj
    exact h.of_comp _
  have hdisj' : Disjoint (span R (Set.range e)) (span R (Set.range n)) := by
    rw [hnN, Submodule.disjoint_def]
    exact hdisj
  have hsumR : LinearIndependent R (Sum.elim e n) := heR.sum_type hnR hdisj'
  have hcatR : LinearIndependent R (cat e n) := hsumR.comp _ (Equiv.injective _)
  have hspan : span R (Set.range (cat e n)) = P := by rw [span_cat, hPsup, hnN]
  have hcard : g = s + k := by
    have h1 := finrank_span_eq_card hbR
    have h2 := finrank_span_eq_card hcatR
    rw [hspan] at h2
    rw [← hP] at h1
    simpa using h1.symm.trans h2

  have hPW : ∀ {x}, x ∈ P → x ∈ W := fun {x} hx => by
    rw [hP] at hx
    rw [← hbW]
    exact span_le_restrictScalars R Ω _ hx
  have hW : span Ω (Set.range (cat e n)) = W := by
    apply le_antisymm
    · refine span_le.2 ?_
      rintro _ ⟨i, rfl⟩
      refine hPW ?_
      rw [← hspan]
      exact subset_span ⟨i, rfl⟩
    · rw [← hbW]
      refine span_le.2 ?_
      rintro _ ⟨i, rfl⟩
      have h : b i ∈ span R (Set.range (cat e n)) := by
        rw [hspan, hP]; exact subset_span ⟨i, rfl⟩
      exact span_le_restrictScalars R Ω _ h
  have hcatΩ : LinearIndependent Ω (cat e n) := by
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, hW, ← hbW, finrank_span_eq_card hb]
    simp [hcard]
  have hsumΩ : LinearIndependent Ω (Sum.elim e n) := by
    have h := hcatΩ.comp _ (finSumFinEquiv (m := s) (n := k)).injective
    simpa [cat, Function.comp_def] using h
  refine ⟨k, e, n, hcatΩ, hPsup, hc', hnV, le_antisymm (span_le.2 ?_) fun v hv => ?_⟩
  · rintro _ ⟨j, rfl⟩; exact hnV j
  · have hvW := hVW hv
    rw [← hW, range_cat, span_union] at hvW
    obtain ⟨y, hy, z, hz, rfl⟩ := mem_sup.1 hvW
    have hzV : z ∈ V := (span_le.2 (by rintro _ ⟨j, rfl⟩; exact hnV j) : span Ω (Set.range n) ≤ V) hz
    have hy0 : y = 0 := eq_zero_of_mem hc' hy (by
      have h := V.sub_mem hv hzV
      simpa using h)
    simpa [hy0] using hz
end GlobalTheory.CompanionTheory.Ar.SatSub
