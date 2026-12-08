-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.FMX.Frm.frames_pure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-08T00:26:06.103312+00:00
-- url     : https://prove2.me/submissions/c6777d93-67d3-4104-b989-c75cb9573c9d

import Mathlib
import Definitions.hex_8d.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_DetMemSubring
import Definitions.hex_e5.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SpecializesOfUnits
import Definitions.hex_16.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsComponentInChartRegularStatement
import Definitions.hex_bd.hex_91.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalFrameOfTwistGenerationStatement
import Definitions.hex_46.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MinorRatioRegularOfMatrixIdentityStatement
import Definitions.hex_c5.hex_46.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MinorExpansionOfScaledProductStatement
import Definitions.hex_22.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CauchyBinetSumPositionedMinorsStatement
import Definitions.hex_8b.hex_09.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TMatBlockDiagDetFactorsStatement
import Definitions.hex_98.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ProdXbPowEqXcOfPowStatement
import Definitions.hex_87.hex_95.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HodgeCptFrameChangeRegular
import Theorems.hex_1b.hex_42.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_Frm_coefF_mem
import Theorems.hex_05.hex_e1.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_Frm_sMin_mem
import Theorems.hex_80.hex_84.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_BlockEmbeddings_stepOf_fst
import Theorems.hex_e3.hex_5d.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_Frm_card_stepCols
import Theorems.hex_6b.hex_d4.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_Frm_stepRows_pos
import Theorems.hex_83.hex_60.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_Frm_xb_full
import Theorems.hex_6c.hex_44.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_Frm_xb_rowsOf
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_1c.hex_f4.Thm_GlobalTheory_T_cauchyBinet_sum_positioned_minors
import Theorems.hex_c9.hex_4b.Thm_GlobalTheory_T_minor_expansion_of_scaled_product
import Theorems.hex_cb.hex_81.Thm_GlobalTheory_T_minor_ratio_regular_of_matrix_identity
import Theorems.hex_86.hex_c2.Thm_GlobalTheory_T_prod_xb_pow_eq_xcOf_pow
import Theorems.hex_80.hex_05.Thm_GlobalTheory_T_tMat_blockDiag_det_factors


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.FlagBun
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.PB.FMX.Frm
variable {Ψ : Type} [Fintype Ψ] {p q : ℕ} {Ω : Type} [Field Ω] {n : Ψ ⊕ Ψ → ℕ}
  {K₀ : Type} [Fintype K₀] {J₀ : K₀ → Type} [∀ k, Fintype (J₀ k)]
namespace GlobalTheory.CompanionTheory.Ar.PB.FMX.Frm
theorem _root_.solution (A : ∀ s, Matrix (Fin (n s)) (Fin (rk Ψ p q s)) Ω) (x₀ : (Σ k, J₀ k) → Ω) (m : Ψ ⊕ Ψ → ℕ)
    (R : Subring Ω)
    (c : ∀ k : NonPluckerBlocks (blkF Ψ p q K₀), baseIdx (idx (p := p) (q := q) J₀ n) (blkF Ψ p q K₀) k)
    (hc0 : ∀ k, xb A x₀ ⟨k, c k⟩ ≠ 0) (hrat : ∀ k i, xb A x₀ ⟨k, i⟩ / xb A x₀ ⟨k, c k⟩ ∈ R)
    (Ts : ∀ s, Matrix (Fin (rk Ψ p q s)) (Fin (rk Ψ p q s)) Ω) (C : ∀ s, Matrix (Fin (n s)) (Fin (rk Ψ p q s)) Ω)
    (B : ∀ s, Matrix (Fin (rk Ψ p q s)) (Fin (n s)) Ω) (hT : ∀ s, (Ts s).det ≠ 0)
    (hAT : ∀ s, A s * Ts s = (xcOf x₀ c ^ m s) • C s) (hBC : ∀ s, B s * C s = 1)
    (hC : ∀ s j l, C s j l ∈ R) (hB : ∀ s l j, B s l j ∈ R) :
    ∃ F : FrameData (idx (p := p) (q := q) J₀ n) Ψ (p + q) Ω (blkF Ψ p q K₀), F.c = c ∧
      ((∀ τ, IsBlockDiag p (F.T τ) ∧ (F.T τ).det ≠ 0) ∧
      (∀ r k, blkF Ψ p q K₀ r = some k → ∀ (i : idx J₀ n k) (h : Matrix (Fin (p + q)) (Fin (p + q)) Ω),
        IsBlockDiag p h →
        detFac p r.2 (F.T r.1) * ∑ I, coefF A ⟨k, i⟩ I * minorIJ (F.T r.1 * h) I (stepCols (p + q) p r.2) =
          (∏ k', xb A x₀ ⟨k', F.c k'⟩ ^ bF m r k') * ∑ I, F.u ⟨k, i⟩ I * minorIJ h I (stepCols (p + q) p r.2)) ∧
      (∀ r k, blkF Ψ p q K₀ r = some k → ∀ I I', IsStepRows (p + q) p r.2 I → IsStepRows (p + q) p r.2 I' →
        ∑ i : idx J₀ n k, F.u' I ⟨k, i⟩ * F.u ⟨k, i⟩ I' = if I = I' then 1 else 0) ∧
      ∀ r, blkF Ψ p q K₀ r = none →
        detFac p r.2 (F.T r.1) * 1 = (∏ k', xb A x₀ ⟨k', F.c k'⟩ ^ bF m r k') * F.υ r) ∧
      (∀ r I, F.u r I ∈ R ∧ F.u' I r ∈ R) ∧
      ∀ r, blkF Ψ p q K₀ r = none → F.υ r ≠ 0 ∧ F.υ r ∈ R ∧ (F.υ r)⁻¹ ∈ R := by
  classical
  have hx : xcOf x₀ c ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => hc0 (baseInl k)
  have hz : ∀ s, zOf A c s ≠ 0 := fun s => by
    by_cases h : 0 < rk Ψ p q s
    · rw [← xb_rowsOf A x₀ c s h]
      exact hc0 _
    · have h0 : rk Ψ p q s = 0 := by omega
      have : IsEmpty (Fin (rk Ψ p q s)) := by rw [h0]; exact Fin.isEmpty
      simp [zOf, Matrix.det_isEmpty]
  have hr : ∀ s (J : Fin (rk Ψ p q s) → Fin (n s)), ((A s).submatrix J id).det / zOf A c s ∈ R := fun s J => by
    by_cases h : 0 < rk Ψ p q s
    · rw [← xb_rowsOf A x₀ c s h, ← xb_full A x₀ s h J]
      exact hrat _ _
    · have h0 : rk Ψ p q s = 0 := by omega
      have : IsEmpty (Fin (rk Ψ p q s)) := by rw [h0]; exact Fin.isEmpty
      simp [zOf, Matrix.det_isEmpty]
  let υs : Ψ ⊕ Ψ → Ω := fun s => ((C s).submatrix (rowsOf c s) id).det
  have hu : ∀ s, υs s ≠ 0 ∧ υs s ∈ R ∧ (υs s)⁻¹ ∈ R ∧
      zOf A c s * (Ts s).det = (xcOf x₀ c ^ m s) ^ rk Ψ p q s * υs s := fun s =>
    GlobalTheory.T.minor_ratio_regular_of_matrix_identity R (A s) (C s) (B s) (Ts s) _ (hAT s) (pow_ne_zero _ hx) (hT s) (hBC s) (hC s) (hB s) (rowsOf c s)
      (hz s) (hr s)
  have hW : ∀ s, (Ts s).det = (xcOf x₀ c ^ m s) ^ rk Ψ p q s * υs s * (zOf A c s)⁻¹ := fun s => by
    have := (hu s).2.2.2
    have h' := hz s
    field_simp
    linear_combination this
  let wt : StepIx Ψ p q → Ω := fun t => Sum.elim (fun _ => 1) (fun τ => υs (.inl τ)) t.1
  have hwt : ∀ t, wt t ≠ 0 ∧ wt t ∈ R ∧ (wt t)⁻¹ ∈ R := fun t => by
    obtain ⟨s | s, a⟩ := t
    · simp [wt, R.one_mem]
    · exact ⟨(hu _).1, (hu _).2.1, (hu _).2.2.1⟩
  let F : FrameData (idx (p := p) (q := q) J₀ n) Ψ (p + q) Ω (blkF Ψ p q K₀) :=
    { c := c
      T := tMat Ts
      u := fun r I => match r with
        | ⟨.inl _, _⟩ => 0
        | ⟨.inr t, J⟩ => wt t * cMin C t J I
      u' := fun I r => match r with
        | ⟨.inl _, _⟩ => 0
        | ⟨.inr t, J⟩ => (wt t)⁻¹ * sMin B t I J
      υ := fun r => (if p ≤ (r.2 : ℕ) + 1 then υs (.inl r.1) else 1) *
        (if (r.2 : ℕ) + 1 = p + q then υs (.inr r.1) else 1) }
  refine ⟨F, rfl, ⟨fun τ => ?_, fun r k hk i h hh => ?_, fun r k hk I I' hI hI' => ?_, fun r hr' => ?_⟩,
    fun r I => ⟨?_, ?_⟩, fun r hr' => ?_⟩
  · obtain ⟨h1, h2, -⟩ := GlobalTheory.T.tMat_blockDiag_det_factors Ts τ
    exact ⟨h1, by show (tMat Ts τ).det ≠ 0; rw [h2]; exact mul_ne_zero (hT _) (hT _)⟩
  · obtain ⟨hp, rfl⟩ : IsProperStep (p + q) p r.2 ∧ k = .inr (stepOf Ψ p q r) := by
      unfold blkF at hk
      split_ifs at hk with hp
      exact ⟨hp, (Option.some.inj hk).symm⟩
    have e1 := GlobalTheory.T.minor_expansion_of_scaled_product A C Ts (xcOf x₀ c) m hAT r.1 (stepOf Ψ p q r) (BlockEmbeddings.stepOf_fst r) i h
      (stepCols (p + q) p r.2) (card_stepCols r)
    have key : detFac p r.2 (tMat Ts r.1) * xcOf x₀ c ^ (m (stepOf Ψ p q r).1 * (((stepOf Ψ p q r).2 : ℕ) + 1)) =
        (∏ k', xb A x₀ ⟨k', c k'⟩ ^ bF m r k') * wt (stepOf Ψ p q r) := by
      rw [GlobalTheory.T.prod_xb_pow_eq_xcOf_pow, (GlobalTheory.T.tMat_blockDiag_det_factors Ts r.1).2.2]
      have hr2 := r.2.2
      obtain ⟨hp1, hp2⟩ := hp
      by_cases hi : (r.2 : ℕ) < p
      · have e : stepOf Ψ p q r = ⟨.inl r.1, ⟨r.2, hi⟩⟩ := dif_pos hi
        have w1 : rkW r.2 = (r.2 : ℕ) + 1 := by simp only [rkW]; omega
        have w2 : rkO r.2 = 0 := by simp only [rkO]; omega
        have hn : ¬ p ≤ (r.2 : ℕ) + 1 := by omega
        rw [e, w1, w2]
        simp only [if_neg hn, if_neg hp2]
        simp [wt, mul_comm]
      · have e : stepOf Ψ p q r = ⟨.inr r.1, ⟨r.2 - p, by show _ < q; omega⟩⟩ := dif_neg hi
        have w1 : rkW r.2 = p := by simp only [rkW]; omega
        have w2 : rkO r.2 = (r.2 : ℕ) - p + 1 := by simp only [rkO]; omega
        have hy : p ≤ (r.2 : ℕ) + 1 := by omega
        have h3 : (Ts (.inl r.1)).det = (xcOf x₀ c ^ m (.inl r.1)) ^ p * υs (.inl r.1) * (zOf A c (.inl r.1))⁻¹ :=
          hW _
        rw [e, w1, w2]
        simp only [if_pos hy, if_neg hp2]
        simp only [wt, Sum.elim_inr, mul_one]
        rw [h3]
        ring
    show detFac p r.2 (tMat Ts r.1) * ∑ I, cMin A (stepOf Ψ p q r) i I * minorIJ (tMat Ts r.1 * h) I _ =
      (∏ k', xb A x₀ ⟨k', c k'⟩ ^ bF m r k') *
        ∑ I, (wt (stepOf Ψ p q r) * cMin C (stepOf Ψ p q r) i I) * minorIJ h I _
    rw [e1]
    simp only [mul_assoc, ← Finset.mul_sum]
    rw [← mul_assoc, key, mul_assoc]
  · obtain ⟨hp, rfl⟩ : IsProperStep (p + q) p r.2 ∧ k = .inr (stepOf Ψ p q r) := by
      unfold blkF at hk
      split_ifs at hk with hp
      exact ⟨hp, (Option.some.inj hk).symm⟩
    have e2 := GlobalTheory.T.cauchyBinet_sum_positioned_minors C B hBC (stepOf Ψ p q r) I I' (hI.1.trans (card_stepCols r)) (hI'.1.trans (card_stepCols r))
      (stepRows_pos r hI) (stepRows_pos r hI')
    have hw := (hwt (stepOf Ψ p q r)).1
    refine Eq.trans ?_ e2
    refine Finset.sum_congr rfl fun J _ => ?_
    show ((wt _)⁻¹ * sMin B _ I J) * (wt _ * cMin C _ J I') = _
    field_simp
  · have hnp : ¬ IsProperStep (p + q) p r.2 := fun hp => by
      unfold blkF at hr'
      rw [if_pos hp] at hr'
      simp at hr'
    have hr2 := r.2.2
    have hpi : p ≤ (r.2 : ℕ) + 1 := by
      by_contra h'
      exact hnp ⟨by omega, by omega⟩
    show detFac p r.2 (tMat Ts r.1) * 1 = (∏ k', xb A x₀ ⟨k', c k'⟩ ^ bF m r k') *
      ((if p ≤ (r.2 : ℕ) + 1 then υs (.inl r.1) else 1) * (if (r.2 : ℕ) + 1 = p + q then υs (.inr r.1) else 1))
    rw [GlobalTheory.T.prod_xb_pow_eq_xcOf_pow, (GlobalTheory.T.tMat_blockDiag_det_factors Ts r.1).2.2]
    simp only [if_pos hpi]
    have h3 : (Ts (.inl r.1)).det = (xcOf x₀ c ^ m (.inl r.1)) ^ p * υs (.inl r.1) * (zOf A c (.inl r.1))⁻¹ := hW _
    have h4 : (Ts (.inr r.1)).det = (xcOf x₀ c ^ m (.inr r.1)) ^ q * υs (.inr r.1) * (zOf A c (.inr r.1))⁻¹ := hW _
    have w1 : rkW r.2 = p := by simp only [rkW]; omega
    by_cases hN : (r.2 : ℕ) + 1 = p + q
    · have w2 : rkO r.2 = q := by simp only [rkO]; omega
      simp only [if_pos hN]
      rw [w1, w2, h3, h4]
      ring
    · have w2 : rkO r.2 = 0 := by
        have : (r.2 : ℕ) + 1 = p := by
          by_contra h'
          exact hnp ⟨h', hN⟩
        simp only [rkO]; omega
      simp only [if_neg hN]
      rw [w1, w2, h3]
      ring
  · obtain ⟨k | t, J⟩ := r
    · exact R.zero_mem
    · exact R.mul_mem (hwt t).2.1 (coefF_mem R C hC ⟨.inr t, J⟩ I)
  · obtain ⟨k | t, J⟩ := r
    · exact R.zero_mem
    · exact R.mul_mem (hwt t).2.2 (sMin_mem R B hB t I J)
  · have hnp : ¬ IsProperStep (p + q) p r.2 := fun hp => by
      unfold blkF at hr'
      rw [if_pos hp] at hr'
      simp at hr'
    show ((if p ≤ (r.2 : ℕ) + 1 then υs (.inl r.1) else 1) * (if (r.2 : ℕ) + 1 = p + q then υs (.inr r.1) else 1)) ≠ 0 ∧
      ((if p ≤ (r.2 : ℕ) + 1 then υs (.inl r.1) else 1) * (if (r.2 : ℕ) + 1 = p + q then υs (.inr r.1) else 1)) ∈ R ∧
      ((if p ≤ (r.2 : ℕ) + 1 then υs (.inl r.1) else 1) * (if (r.2 : ℕ) + 1 = p + q then υs (.inr r.1) else 1))⁻¹ ∈ R
    have g : ∀ (P : Prop) [Decidable P] (s : Ψ ⊕ Ψ), (if P then υs s else 1) ≠ 0 ∧ (if P then υs s else 1) ∈ R ∧
        (if P then υs s else 1)⁻¹ ∈ R := fun P _ s => by
      split_ifs
      · exact ⟨(hu s).1, (hu s).2.1, (hu s).2.2.1⟩
      · simp [R.one_mem]
    obtain ⟨a1, a2, a3⟩ := g (p ≤ (r.2 : ℕ) + 1) (.inl r.1)
    obtain ⟨b1, b2, b3⟩ := g ((r.2 : ℕ) + 1 = p + q) (.inr r.1)
    refine ⟨mul_ne_zero a1 b1, R.mul_mem a2 b2, ?_⟩
    rw [mul_inv]
    exact R.mul_mem a3 b3
end GlobalTheory.CompanionTheory.Ar.PB.FMX.Frm
