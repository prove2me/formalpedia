-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.not_relevant_of_dim_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:25:53.426542+00:00
-- url     : https://prove2.me/submissions/f595abee-7793-42d9-925d-a1238b7b8b2f

import Definitions.hex_c7.hex_4f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_HasympAll
import Definitions.hex_06.hex_48.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_NotRelevantOfDimZero
import Theorems.hex_4e.hex_53.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_card_le_dim
import Theorems.hex_5c.hex_e7.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_isHomogeneous_lex_iff
import Theorems.hex_1b.hex_dc.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_isMultiHomogIdeal_sup_span


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
theorem _root_.solution {W : Ideal (MRing ι)} [W.IsPrime] (hWm : IsMultiHomogIdeal W)
    (hd : ringKrullDim (MRing ι ⧸ W) = ((0 + Fintype.card K : ℕ) : WithBot ℕ∞))
    {s : MRing ι} {c : K → ℕ} (hs : IsMultiHomog s c) (hsW : s ∉ W) {W' : Ideal (MRing ι)}
    (hW' : W' ∈ (W ⊔ Ideal.span {s}).minimalPrimes) : ¬ IsRelevant W' := by
  classical
  intro hrel
  have hW'p : W'.IsPrime := hW'.1.1
  have hJ : IsMultiHomogIdeal (W ⊔ Ideal.span {s}) := isMultiHomogIdeal_sup_span hWm hs
  have hW'm : IsMultiHomogIdeal W' := by
    let e := Fintype.equivFin K
    letI : DecidableEq (Lex (Fin (Fintype.card K) → ℕ)) := lexDecEq (Fintype.card K)
    letI : GradedAlgebra (weightedHomogeneousSubmodule ℤ (lexW (ι := ι) e)) :=
      MvPolynomial.weightedGradedAlgebra ℤ (lexW (ι := ι) e)
    rw [← isHomogeneous_lex_iff e] at hJ ⊢
    have hcore := hW'p.homogeneousCore (𝒜 := weightedHomogeneousSubmodule ℤ (lexW (ι := ι) e))
    have hle : W ⊔ Ideal.span {s} ≤
        (W'.homogeneousCore (weightedHomogeneousSubmodule ℤ (lexW (ι := ι) e))).toIdeal := by
      rw [← hJ.toIdeal_homogeneousCore_eq_self]
      exact Ideal.homogeneousCore_mono _ hW'.1.2
    have hge := hW'.2 ⟨hcore, hle⟩ (Ideal.toIdeal_homogeneousCore_le _ _)
    have heq : (W'.homogeneousCore (weightedHomogeneousSubmodule ℤ (lexW (ι := ι) e))).toIdeal = W' :=
      le_antisymm (Ideal.toIdeal_homogeneousCore_le _ _) hge
    rw [← heq]
    exact (W'.homogeneousCore (weightedHomogeneousSubmodule ℤ (lexW (ι := ι) e))).isHomogeneous
  have h1 := card_le_dim hW'p hW'm hrel
  have hWW' : W ≤ W' := le_trans le_sup_left hW'.1.2
  have hsW' : s ∈ W' :=
    hW'.1.2 ((le_sup_right : Ideal.span {s} ≤ W ⊔ Ideal.span {s}) (Ideal.mem_span_singleton_self s))
  let g : MRing ι ⧸ W →+* MRing ι ⧸ W' := Ideal.Quotient.factor hWW'
  have hg : ∀ a ∈ Ideal.span {Ideal.Quotient.mk W s}, g a = 0 := by
    intro a ha
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    rw [map_mul]
    have : g (Ideal.Quotient.mk W s) = 0 := by
      simp only [g, Ideal.Quotient.factor_mk]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hsW'
    rw [this, mul_zero]
  let f : (MRing ι ⧸ W) ⧸ Ideal.span {Ideal.Quotient.mk W s} →+* MRing ι ⧸ W' :=
    Ideal.Quotient.lift _ g hg
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨Ideal.Quotient.mk _ (Ideal.Quotient.mk W x), rfl⟩
  have hnz : Ideal.Quotient.mk W s ∈ nonZeroDivisors (MRing ι ⧸ W) := by
    apply mem_nonZeroDivisors_of_ne_zero
    intro h0
    exact hsW (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  have h2 : ((Fintype.card K : ℕ) : WithBot ℕ∞) + 1 ≤ ((0 + Fintype.card K : ℕ) : WithBot ℕ∞) := by
    calc ((Fintype.card K : ℕ) : WithBot ℕ∞) + 1 ≤ ringKrullDim (MRing ι ⧸ W') + 1 := by
          gcongr
      _ ≤ ringKrullDim ((MRing ι ⧸ W) ⧸ Ideal.span {Ideal.Quotient.mk W s}) + 1 := by
          gcongr
          exact ringKrullDim_le_of_surjective f hf
      _ ≤ ringKrullDim (MRing ι ⧸ W) := ringKrullDim_quotient_succ_le_of_nonZeroDivisor hnz
      _ = _ := hd
  rw [zero_add] at h2
  have h3 : (((Fintype.card K + 1 : ℕ)) : WithBot ℕ∞) ≤ ((Fintype.card K : ℕ) : WithBot ℕ∞) := by
    exact_mod_cast h2
  have h4 := WithBot.coe_le_coe.mp h3
  have h5 : ((Fintype.card K + 1 : ℕ) : ℕ∞) ≤ ((Fintype.card K : ℕ) : ℕ∞) := h4
  exact absurd (Nat.cast_le.mp h5) (by omega)
end ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
