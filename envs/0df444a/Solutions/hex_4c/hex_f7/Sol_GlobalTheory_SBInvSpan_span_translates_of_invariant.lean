-- Prove2me | solution 1 for GlobalTheory.SBInvSpan.span_translates_of_invariant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:16:09.005216+00:00
-- url     : https://prove2.me/submissions/b20dd4b7-1829-4b98-a3c5-6d04b209cf07

import Mathlib
import Definitions.hex_7d.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MatrixMeasurableSpace
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_9d.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralCombinationGlLattice
import Theorems.hex_2a.hex_14.Thm_GlobalTheory_SBInvSpan_int_zero
import Theorems.hex_22.hex_b7.Thm_GlobalTheory_SBInvSpan_int_one
import Theorems.hex_d7.hex_5b.Thm_GlobalTheory_SBInvSpan_exists_period
import Theorems.hex_a2.hex_43.Thm_GlobalTheory_SBInvSpan_exists_one_add_mem
import Theorems.hex_dc.hex_45.Thm_GlobalTheory_SBInvSpan_rel_equivalence
import Theorems.hex_be.hex_6a.Thm_GlobalTheory_SBInvSpan_rel_iff
import Theorems.hex_2a.hex_63.Thm_GlobalTheory_SBInvSpan_boxInd_mem_SB
import Theorems.hex_63.hex_8c.Thm_GlobalTheory_SBInvSpan_boxInd_congr
import Theorems.hex_01.hex_25.Thm_GlobalTheory_SBInvSpan_mem_span_classes

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel
open scoped Matrix
open Filter Topology GlobalTheory.SplitWeil GlobalTheory.SplitFlip
noncomputable section
open GlobalTheory GlobalTheory.SBInvSpan
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
open Classical
namespace GlobalTheory.SBInvSpan
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n d : ℕ),
    (∀ (X : Matrix (Fin n) (Fin d) k) (c : k), c ≠ 0 → ∃ h : GL (Fin d) k, ∀ Y : Matrix (Fin n) (Fin d) k,
      (∃ (A : Matrix (Fin n) (Fin n) k) (B : Matrix (Fin n) (Fin d) k), (∀ i j, A i j ∈ 𝒪[k]) ∧ (∀ i j, B i j ∈ 𝒪[k]) ∧ Y = A * X + c • B) ↔
        ∀ i j, (Y * (h : Matrix (Fin d) (Fin d) k)) i j ∈ 𝒪[k]) →
    ∀ K : Subgroup (GL (Fin n) k), IsOpen (K : Set (GL (Fin n) k)) →
    ∃ A : Set (Matrix (Fin n) (Fin d) k → ℂ), A.Finite ∧ (∀ a ∈ A, a ∈ GlobalTheory.SplitWeil.SB (Matrix (Fin n) (Fin d) k)) ∧
      ∀ φ ∈ GlobalTheory.SplitWeil.SB (Matrix (Fin n) (Fin d) k), (∀ g ∈ K, ∀ Y, φ ((g : Matrix (Fin n) (Fin n) k) * Y) = φ Y) →
        φ ∈ Submodule.span ℂ {χ : Matrix (Fin n) (Fin d) k → ℂ | ∃ a ∈ A, ∃ h : GL (Fin d) k, χ = fun Y => a (Y * (h : Matrix (Fin d) (Fin d) k))} := by
  intro k _ _ _ _ n d H K hK
  obtain ⟨t, ht, htv, hgK⟩ := exists_one_add_mem K hK
  obtain ⟨F, hF⟩ := (isCompact_intMatrix (k := k) (m := Fin n) (n := Fin d)).elim_finite_subcover
    (fun X' : {X' : Matrix (Fin n) (Fin d) k // ∀ i j, X' i j ∈ 𝒪[k]} =>
      {Z : Matrix (Fin n) (Fin d) k | ∀ i j, (t⁻¹ • (Z - X'.1)) i j ∈ 𝒪[k]})
    (fun X' => (isOpen_intMatrix (k := k) (m := Fin n) (n := Fin d)).preimage (by fun_prop))
    (fun Z hZ => Set.mem_iUnion.2 ⟨⟨Z, hZ⟩, by simpa using int_zero (k := k) (m := Fin n) (p := Fin d)⟩)
  refine ⟨(fun X' : {X' : Matrix (Fin n) (Fin d) k // ∀ i j, X' i j ∈ 𝒪[k]} => boxInd t X'.1) '' (F : Set _), F.finite_toSet.image _, ?_, ?_⟩
  · rintro _ ⟨X', -, rfl⟩; exact boxInd_mem_SB ht _
  intro φ hφ hinv
  obtain ⟨s, hs, hper⟩ := exists_period φ hφ
  have hc : s / t ≠ 0 := div_ne_zero hs ht
  have htc : t * (s / t) = s := mul_div_cancel₀ s ht
  have hR := rel_equivalence (m := Fin n) (p := Fin d) (c := s / t) htv
  have hopen : ∀ X, IsOpen {Y | Rel t (s / t) X Y} := fun X => by
    obtain ⟨h, hh⟩ := H X (s / t) hc
    have e : {Y | Rel t (s / t) X Y} = (fun Y : Matrix (Fin n) (Fin d) k =>
        t⁻¹ • (Y * (h : Matrix (Fin d) (Fin d) k) - X * (h : Matrix (Fin d) (Fin d) k))) ⁻¹'
          {Z | ∀ i j, Z i j ∈ 𝒪[k]} := Set.ext fun Y => rel_iff ht hh Y
    rw [e]
    exact (isOpen_intMatrix (k := k) (m := Fin n) (n := Fin d)).preimage (by fun_prop)
  have hconst : ∀ X Y, Rel t (s / t) X Y → φ Y = φ X := by
    rintro X _ ⟨A, B, hA, hB, rfl⟩
    obtain ⟨g, hgK', hgv⟩ := hgK A hA
    have e : X + t • (A * X + (s / t) • B) = (g : Matrix (Fin n) (Fin n) k) * X + s • B := by
      rw [hgv, Matrix.add_mul, Matrix.one_mul, smul_add, Matrix.smul_mul, smul_smul, htc, add_assoc]
    rw [e, hper _ _ hB, hinv g hgK' X]
  refine Submodule.span_mono ?_ (mem_span_classes _ hR hopen φ hφ.2 hconst)
  rintro _ ⟨X, rfl⟩
  obtain ⟨h, hh⟩ := H X (s / t) hc
  have hXh : ∀ i j, (X * (h : Matrix (Fin d) (Fin d) k)) i j ∈ 𝒪[k] :=
    (hh X).1 ⟨1, 0, int_one, int_zero, by simp⟩
  obtain ⟨X', hX'F, hX'⟩ := Set.mem_iUnion₂.1 (hF hXh)
  refine ⟨boxInd t X'.1, ⟨X', hX'F, rfl⟩, h, ?_⟩
  rw [← boxInd_congr hX']
  funext Y
  simp only [boxInd]
  by_cases hr : Rel t (s / t) X Y
  · rw [if_pos hr, if_pos ((rel_iff ht hh Y).1 hr)]
  · rw [if_neg hr, if_neg (fun h' => hr ((rel_iff ht hh Y).2 h'))]
end GlobalTheory.SBInvSpan
