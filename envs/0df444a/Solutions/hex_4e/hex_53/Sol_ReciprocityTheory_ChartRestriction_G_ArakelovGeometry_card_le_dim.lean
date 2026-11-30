-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.card_le_dim
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:23:07.609405+00:00
-- url     : https://prove2.me/submissions/ba04a7e4-9cab-4679-9b4d-9bd0a5aa2245

import Definitions.hex_c7.hex_4f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_HasympAll
import Definitions.hex_06.hex_48.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_NotRelevantOfDimZero
import Theorems.hex_4a.hex_f5.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_killB_X
import Theorems.hex_c1.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_le_comap_killB
import Theorems.hex_48.hex_1e.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_comap_killB_mono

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
theorem _root_.solution {P : Ideal (MRing ι)} (hPp : P.IsPrime) (hPm : IsMultiHomogIdeal P)
    (hrel : IsRelevant P) : ((Fintype.card K : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (MRing ι ⧸ P) := by
  classical
  haveI := hPp
  let T : ℕ → Finset K := fun j => Finset.univ.filter fun k => ((Fintype.equivFin K k : ℕ) < j)
  let Q : ℕ → Ideal (MRing ι) := fun j => P.comap (killB (T j))
  have hQp : ∀ j, (Q j).IsPrime := fun j => Ideal.comap_isPrime _ _
  have hPQ : ∀ j, P ≤ Q j := fun j => le_comap_killB hPm (T j)
  have hT : ∀ j, T j ⊆ T (j + 1) := by
    intro j k hk
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    omega
  have hlt : ∀ j < Fintype.card K, Q j < Q (j + 1) := by
    intro j hj
    refine lt_of_le_of_ne (comap_killB_mono hPm (hT j)) ?_
    intro heq
    set k := (Fintype.equivFin K).symm ⟨j, hj⟩ with hk
    have hkv : ((Fintype.equivFin K k : Fin _) : ℕ) = j := by simp [hk]
    obtain ⟨i, hi⟩ := hrel k
    have hin : k ∈ T (j + 1) := by
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    have hout : k ∉ T j := by
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    have h1 : (X ⟨k, i⟩ : MRing ι) ∈ Q (j + 1) := by
      rw [Ideal.mem_comap, killB_X, if_pos hin]
      exact P.zero_mem
    have h2 : (X ⟨k, i⟩ : MRing ι) ∉ Q j := by
      rw [Ideal.mem_comap, killB_X, if_neg hout]
      exact hi
    exact h2 (heq ▸ h1)
  let f : Fin (Fintype.card K + 1) → PrimeSpectrum.zeroLocus (P : Set (MRing ι)) :=
    fun j => ⟨⟨Q j, hQp j⟩, fun x hx => hPQ j hx⟩
  let s : LTSeries (PrimeSpectrum.zeroLocus (P : Set (MRing ι))) :=
    ⟨Fintype.card K, f, fun j => by
      first
      | exact Subtype.mk_lt_mk.mpr (PrimeSpectrum.asIdeal_lt_asIdeal.mp (hlt j j.isLt))
      | exact (hlt j j.isLt)⟩
  rw [ringKrullDim_quotient]
  exact Order.LTSeries.length_le_krullDim s
end ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
