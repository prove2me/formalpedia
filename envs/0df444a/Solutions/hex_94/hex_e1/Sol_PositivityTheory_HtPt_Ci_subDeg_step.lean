-- Prove2me | solution 1 for PositivityTheory.HtPt.Ci.subDeg_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:58:46.96155+00:00
-- url     : https://prove2.me/submissions/41a25b08-a93e-474d-baa8-59c688d4e115

import Mathlib
import Definitions.hex_47.hex_28.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsSplitGaussChars
import Definitions.hex_b1.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_BundleDegreeEqSumValuationsStatement
import Definitions.hex_0d.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SubAndQuotientBundlesStatement
import Definitions.hex_aa.hex_be.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CiGrAlg
import Theorems.hex_5d.hex_fb.Thm_PositivityTheory_HtPt_Ci_step_basis
import Theorems.hex_6d.hex_ce.Thm_GlobalTheory_CompanionTheory_Ar_Crv_Inhab_deg_eq
import Theorems.hex_f2.hex_6b.Thm_GlobalTheory_CompanionTheory_Ar_Crv_Inhab_v_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open GlobalTheory.CompanionTheory.Ar.Crv
namespace PositivityTheory.HtPt.Ci
variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V] {n : ℕ}
private theorem isLatOf_sub_of_basis_castLE (C : ACurve K) {Λ : C.I → AddSubgroup V} (i : C.I)
    (e : Module.Basis (Fin n) K V) {s : ℕ} (hs : s ≤ n) {W : Submodule K V}
    (ε : Module.Basis (Fin s) K W)
    (h2 : ∀ (x : W) k, e.repr x (Fin.castLE hs k) = ε.repr x k)
    (h3 : ∀ (x : W) (l : Fin n), s ≤ l → e.repr x l = 0)
    (he : IsLatOf C i e (Λ i)) : IsLatOf C i ε (sub C Λ W i) := by
  unfold IsLatOf at he ⊢
  intro x
  have hx : x ∈ sub C Λ W i ↔ (x : V) ∈ Λ i := Iff.rfl
  rw [hx, he]
  constructor
  · intro h k
    rw [← h2]
    exact h _
  · intro h q
    by_cases hq : (q : ℕ) < s
    · have hq' : q = Fin.castLE hs ⟨q, hq⟩ := rfl
      rw [hq', h2]
      exact h _
    · rw [h3 x q (by omega)]
      simp
private theorem v_repr_le_one_of_basis_change (C : ACurve K) (i : C.I) {ι ι' : Type} [Fintype ι] [Fintype ι']
    (e : Module.Basis ι K V) (e' : Module.Basis ι' K V) (hee : ∀ k l, C.v i (e'.repr (e k) l) ≤ 1)
    (x : V) (hx : ∀ k, C.v i (e.repr x k) ≤ 1) (l : ι') : C.v i (e'.repr x l) ≤ 1 := by
  have hsum : e'.repr x l = ∑ k, e.repr x k * e'.repr (e k) l := by
    conv_lhs => rw [← e.sum_repr x]
    simp only [map_sum, map_smul, Finsupp.coe_finset_sum, Finset.sum_apply, Finsupp.smul_apply,
      smul_eq_mul]
  rw [hsum]
  apply Valuation.map_sum_le
  intro k _
  rw [map_mul]
  exact mul_le_one' (hx k) (hee k l)
private theorem finite_setOf_not_isLatOf (C : ACurve K) {Λ : C.I → AddSubgroup V} (hΛ : IsBun C Λ)
    (β : Module.Basis (Fin n) K V) : {i | ¬ IsLatOf C i β (Λ i)}.Finite := by
  obtain ⟨-, b0, hb0⟩ := hΛ
  have hfin : ∀ e : K, {i | 1 < C.v i e}.Finite := by
    intro e
    by_cases he : e = 0
    · simp [he]
    · exact (C.fin e he).subset (fun i hi => ne_of_gt hi)
  have hS : ({i | ¬IsLatOf C i b0 (Λ i)} ∪ (⋃ k, ⋃ l, {i | 1 < C.v i (β.repr (b0 k) l)}) ∪
      (⋃ k, ⋃ l, {i | 1 < C.v i (b0.repr (β k) l)})).Finite :=
    (hb0.union (Set.finite_iUnion fun k => Set.finite_iUnion fun l => hfin _)).union
      (Set.finite_iUnion fun k => Set.finite_iUnion fun l => hfin _)
  apply hS.subset
  intro i hi
  by_contra hni
  apply hi
  simp only [Set.mem_union, Set.mem_iUnion, Set.mem_setOf_eq, not_or, not_exists, not_lt,
    not_not] at hni
  obtain ⟨⟨h0, h1⟩, h2⟩ := hni
  unfold IsLatOf at h0 ⊢
  intro x
  rw [h0 x]
  exact ⟨fun hx l => v_repr_le_one_of_basis_change C i b0 β h1 x hx l, fun hx l => v_repr_le_one_of_basis_change C i β b0 h2 x hx l⟩
private theorem isLatOf_reindex' (C : ACurve K) (i : C.I) {U : Type} [AddCommGroup U] [Module K U]
    {m r : ℕ} (d : Module.Basis (Fin m) K U) (e : Fin m ≃ Fin r) (L : AddSubgroup U)
    (h : IsLatOf C i d L) : IsLatOf C i (d.reindex e) L := by
  unfold IsLatOf at h ⊢
  intro x
  rw [h x]
  simp only [Module.Basis.repr_reindex_apply]
  exact ⟨fun hx q => hx _, fun hx k => by simpa using hx (e k)⟩
end PositivityTheory.HtPt.Ci
end

set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Crv
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Ci
variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V] {n : ℕ}
namespace PositivityTheory.HtPt.Ci
theorem _root_.solution [FiniteDimensional K V] (C : ACurve K) {Λ : C.I → AddSubgroup V} (hΛ : IsBun C Λ)
    (β : Module.Basis (Fin n) K V) (b : C.I → Module.Basis (Fin n) K V) (hb : ∀ i, IsLatOf C i (b i) (Λ i))
    {s : ℕ} (hs : s ≤ n) (tri : ∀ i (k l : Fin n), (k : ℕ) < s → k < l → β.repr (b i k) l = 0) :
    (∀ i, ∏ k : Fin s, β.repr (b i (Fin.castLE hs k)) (Fin.castLE hs k) ≠ 0) ∧
      {i | C.v i (∏ k : Fin s, β.repr (b i (Fin.castLE hs k)) (Fin.castLE hs k)) ≠ 1}.Finite ∧
      subDeg C Λ (Submodule.span K (β '' {k | (k : ℕ) < s})) =
        ∑ᶠ i, (C.w i : ℤ) * WithZero.log (C.v i (∏ k : Fin s, β.repr (b i (Fin.castLE hs k)) (Fin.castLE hs k))) := by
  set W := Submodule.span K (β '' {k | (k : ℕ) < s}) with hWdef
  obtain ⟨γ, hγ1, hγ2, hγ3⟩ := step_basis β hs (W := W) rfl
  have hbi : ∀ i, W = Submodule.span K ((b i) '' {k | (k : ℕ) < s}) := by
    intro i
    obtain ⟨δ, -, -, -⟩ := step_basis (b i) hs (W := Submodule.span K ((b i) '' {k | (k : ℕ) < s})) rfl
    symm
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [Submodule.span_le]
      rintro _ ⟨k, hk, rfl⟩
      rw [SetLike.mem_coe, hWdef, β.mem_span_image]
      intro l hl
      rw [Finset.mem_coe, Finsupp.mem_support_iff] at hl
      simp only [Set.mem_setOf_eq]
      by_contra hls
      exact hl (tri i k l hk (Fin.lt_iff_val_lt_val.mpr (by simp only [Set.mem_setOf_eq] at hk; omega)))
    · rw [Module.finrank_eq_card_basis δ, Module.finrank_eq_card_basis γ]
  choose δ hδ1 hδ2 hδ3 using fun i => step_basis (b i) hs (hbi i)
  have hlat : ∀ i, IsLatOf C i (δ i) (sub C Λ W i) :=
    fun i => isLatOf_sub_of_basis_castLE C i (b i) hs (δ i) (hδ2 i) (hδ3 i) (hb i)
  have hD : ∀ i, γ.det (δ i) = ∏ k : Fin s, β.repr (b i (Fin.castLE hs k)) (Fin.castLE hs k) := by
    intro i
    rw [Module.Basis.det_apply, Matrix.det_of_isUpperTriangular]
    · apply Finset.prod_congr rfl
      intro k _
      rw [Module.Basis.toMatrix_apply, ← hγ2, hδ1]
    · intro k l hlk
      rw [Module.Basis.toMatrix_apply, ← hγ2, hδ1]
      exact tri i _ _ (by simp) (Fin.lt_iff_val_lt_val.mpr (by simpa using hlk))
  have hne : ∀ i, ∏ k : Fin s, β.repr (b i (Fin.castLE hs k)) (Fin.castLE hs k) ≠ 0 := by
    intro i
    rw [← hD]
    exact (γ.isUnit_det (δ i)).ne_zero
  have hfinP : {i | C.v i (∏ k : Fin s, β.repr (b i (Fin.castLE hs k)) (Fin.castLE hs k)) ≠ 1}.Finite := by
    apply (finite_setOf_not_isLatOf C hΛ β).subset
    intro i hi hβ
    apply hi
    rw [← hD]
    exact Inhab.v_det C (isLatOf_sub_of_basis_castLE C i β hs γ hγ2 hγ3 hβ) (hlat i)
  refine ⟨hne, hfinP, ?_⟩
  have hr : Module.finrank K W = s := by rw [Module.finrank_eq_card_basis γ, Fintype.card_fin]
  set e : Fin s ≃ Fin (Module.finrank K W) := finCongr hr.symm
  have hdeg : subDeg C Λ W = ∑ᶠ i, (C.w i : ℤ) *
      WithZero.log (C.v i ((Module.finBasis K W).det ((δ i).reindex e))) :=
    Inhab.deg_eq C _ (fun i => isLatOf_reindex' C i (δ i) e _ (hlat i))
  rw [hdeg]
  set c := (Module.finBasis K W).det (γ.reindex e)
  have hc : c ≠ 0 := ((Module.finBasis K W).isUnit_det _).ne_zero
  have hsplit : ∀ i, (Module.finBasis K W).det ((δ i).reindex e) =
      c * ∏ k : Fin s, β.repr (b i (Fin.castLE hs k)) (Fin.castLE hs k) := by
    intro i
    rw [← hD, ← (Module.finBasis K W).det_mul_det (γ.reindex e) ((δ i).reindex e),
      Module.Basis.det_reindex]
    congr 2
    ext k
    simp
  simp_rw [hsplit]
  have hlog : ∀ i, (C.w i : ℤ) * WithZero.log (C.v i (c * ∏ k : Fin s, β.repr (b i (Fin.castLE hs k)) (Fin.castLE hs k))) =
      (C.w i : ℤ) * WithZero.log (C.v i c) +
        (C.w i : ℤ) * WithZero.log (C.v i (∏ k : Fin s, β.repr (b i (Fin.castLE hs k)) (Fin.castLE hs k))) := by
    intro i
    rw [map_mul, WithZero.log_mul ((C.v i).ne_zero_iff.mpr hc) ((C.v i).ne_zero_iff.mpr (hne i)), mul_add]
  simp_rw [hlog]
  rw [finsum_add_distrib, C.prod c hc, zero_add]
  · apply (C.fin c hc).subset
    intro i hi h1
    apply hi
    simp [h1]
  · apply hfinP.subset
    intro i hi h1
    apply hi
    simp [h1]
end PositivityTheory.HtPt.Ci
