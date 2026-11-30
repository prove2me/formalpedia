-- Prove2me | solution 1 for crossings_in_window_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:20:45.477048+00:00
-- url     : https://prove2.me/submissions/81107c52-3f32-4e34-8c50-09da1806506d

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_12.hex_c8.Thm_strictMonoOn_of_rderiv_pos
public import Theorems.hex_f6.hex_06.Thm_phase_window
public import Theorems.hex_39.hex_d3.Thm_crossingMult_eq_card
public import Theorems.hex_81.hex_4a.Thm_isUnit_one_sub_smul_of_injective
public import Theorems.hex_67.hex_99.Thm_exp_mul_I_injOn_Ico
public import Theorems.hex_ff.hex_71.Thm_norm_exp_mul_I_sub_le
public import Theorems.hex_c7.hex_7d.Thm_norm_sub_smul_le_of_mem_span_eigen

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open Module Set Metric Filter Topology Complex MeasureTheory
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
theorem _root_.solution {n : ℕ} (hn : finrank ℂ F = n) {V A : ℝ → F →L[ℂ] F}
    {tl tr α δ : ℝ} (hle : tl ≤ tr)
    (hVu : ∀ t ∈ Icc tl tr, V t ∈ unitary (F →L[ℂ] F)) (hVc : ContinuousOn V (Icc tl tr))
    (hVd : ∀ t ∈ Ico tl tr, HasDerivWithinAt V (I • (V t * A t)) (Ici t) t)
    (hAs : ∀ t ∈ Ico tl tr, IsSelfAdjoint (A t))
    (hAsp : ∀ t ∈ Ico tl tr, ∀ x, x ≠ 0 → 0 < RCLike.re ⟪x, A t x⟫_ℂ)
    (hδ0 : 0 < δ) (hδ : δ ≤ Real.pi)
    (hgapA : ∀ t ∈ Icc tl tr, ∀ y, y ≠ 0 → (V t - exp ((α + δ : ℝ) * I) • 1) y ≠ 0)
    (s : Finset ℝ) (hs : ↑s ⊆ Ico tl tr) :
    ∃ Y : Submodule ℂ F, (∑ t ∈ s, crossingMult V α t) ≤ (finrank ℂ Y : ℕ∞) ∧
      ∀ y ∈ Y, ‖(V tr - exp (α * I) • 1) y‖ ≤ ‖exp (δ * I) - 1‖ * ‖y‖ := by
  classical
  have hpi := Real.pi_pos
  set β : ℝ := α + δ with hβ
  obtain ⟨φ, hφc, hφe, hφd, hφr⟩ := phase_window hn (β := β) hle hVu hVc hVd hAs
    (fun t ht => isUnit_one_sub_smul_of_injective (V t) β (hgapA t ht))
  haveI : Nonempty (OrthonormalBasis (Fin n) ℂ F) :=
    ⟨(stdOrthonormalBasis ℂ F).reindex (finCongr hn)⟩
  choose! u hu using hφd
  have hsm : ∀ k, StrictMonoOn (φ k) (Icc tl tr) := fun k =>
    strictMonoOn_of_rderiv_pos (hφc k).continuousOn (fun t ht => hu t ht k)
      (fun t ht => (hAsp t ht _ ((u t).orthonormal.ne_zero k)).le)
      (fun t ht => hAsp t (Ioo_subset_Ico_self ht) _ ((u t).orthonormal.ne_zero k))
  have hmult : ∀ t ∈ Icc tl tr, crossingMult V α t =
      ((Finset.univ.filter fun k => φ k t = α).card : ℕ∞) := by
    intro t ht
    obtain ⟨e, he⟩ := hφe t ht
    rw [crossingMult_eq_card e (fun k => φ k t) he]
    congr 2
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      exact exp_mul_I_injOn_Ico (β - 2 * Real.pi)
        ⟨(hφr k t).1.le, by linarith [(hφr k t).2]⟩ ⟨by linarith, by linarith⟩ h
    · intro h; rw [h]
  have htr : tr ∈ Icc tl tr := ⟨hle, le_rfl⟩
  set K := Finset.univ.filter fun k => φ k tr ∈ Ioo α β with hK
  -- counting the crossings
  set P := (s ×ˢ (Finset.univ : Finset (Fin n))).filter fun p => φ p.2 p.1 = α with hP
  have hPcard : P.card = ∑ t ∈ s, (Finset.univ.filter fun k => φ k t = α).card := by
    rw [hP, Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.card_filter]
  have hPK : P.card ≤ K.card := by
    refine Finset.card_le_card_of_injOn (fun p => p.2) ?_ ?_
    · intro p hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_filter.1 hp
      obtain ⟨hpt, -⟩ := Finset.mem_product.1 hp1
      have htI := hs hpt
      show p.2 ∈ K
      rw [hK, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, (hφr _ _).2⟩
      rw [← hp2]
      exact hsm p.2 (Ico_subset_Icc_self htI) htr htI.2
    · intro p hp p' hp' hpp
      obtain ⟨hp1, hp2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hp)
      obtain ⟨hp1', hp2'⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hp')
      have hk : p.2 = p'.2 := hpp
      have ht : p.1 = p'.1 := by
        refine (hsm p.2).injOn (Ico_subset_Icc_self (hs (Finset.mem_product.1 hp1).1))
          (Ico_subset_Icc_self (hs (Finset.mem_product.1 hp1').1)) ?_
        rw [hp2, hk, hp2']
      exact Prod.ext ht hk
  -- the subspace
  obtain ⟨e, he⟩ := hφe tr htr
  let v : {k // k ∈ K} → F := fun k => e k
  have hv : Orthonormal ℂ v := e.orthonormal.comp _ Subtype.val_injective
  refine ⟨Submodule.span ℂ (Set.range v), ?_, fun y hy => ?_⟩
  · rw [finrank_span_eq_card hv.linearIndependent, Fintype.card_coe]
    calc ∑ t ∈ s, crossingMult V α t
        = ∑ t ∈ s, ((Finset.univ.filter fun k => φ k t = α).card : ℕ∞) :=
          Finset.sum_congr rfl fun t ht => hmult t (Ico_subset_Icc_self (hs ht))
      _ = ((P.card : ℕ) : ℕ∞) := by rw [hPcard]; push_cast; rfl
      _ ≤ (K.card : ℕ∞) := by exact_mod_cast hPK
  · refine norm_sub_smul_le_of_mem_span_eigen hv (V tr) (fun k => exp (φ k tr * I))
      (fun k => he k) _ (norm_nonneg _) (fun k => ?_) hy
    have hk := (Finset.mem_filter.1 k.2).2
    exact norm_exp_mul_I_sub_le
      (by rw [abs_le]; constructor <;> linarith [hk.1, hk.2]) hδ
