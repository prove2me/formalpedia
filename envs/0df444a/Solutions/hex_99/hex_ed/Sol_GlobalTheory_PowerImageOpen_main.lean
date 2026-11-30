-- Prove2me | solution 1 for GlobalTheory.PowerImageOpen.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T16:20:11.293466+00:00
-- url     : https://prove2.me/submissions/c989e88a-37e2-4a55-aedf-835d18278ca7

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_91.hex_c3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_FiniteAlgebraLocalCompletion
import Definitions.hex_a2.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegralOfBounded
import Theorems.hex_23.hex_bf.Thm_GlobalTheory_PowerImageOpen_isClosed_range
import Theorems.hex_6d.hex_ef.Thm_GlobalTheory_PowerImageOpen_exists_coords
import Theorems.hex_b4.hex_ba.Thm_GlobalTheory_PowerImageOpen_isCompact_ball
import Theorems.hex_03.hex_c6.Thm_GlobalTheory_PowerImageOpen_bounded
import Theorems.hex_5f.hex_54.Thm_GlobalTheory_PowerImageOpen_integral_of_bounded
import Theorems.hex_92.hex_ad.Thm_GlobalTheory_PowerImageOpen_mem_of_integral
import Theorems.hex_46.hex_77.Thm_GlobalTheory_PowerImageOpen_finite_quotient
import Theorems.hex_c2.hex_37.Thm_GlobalTheory_PowerImageOpen_adicComplete
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Topology Filter
open GlobalTheory GlobalTheory.PowerImageOpen
variable {l : ℕ} [Fact l.Prime] {LL : Type} [Field LL] [Algebra ℚ_[l] LL] [TopologicalSpace LL]
  {O : Type} [CommRing O] [Algebra O LL]
namespace GlobalTheory.PowerImageOpen
theorem _root_.solution (l : ℕ) [Fact l.Prime] (LL : Type) [Field LL] [Algebra ℚ_[l] LL] [TopologicalSpace LL]
    (O : Type) [CommRing O] [Algebra O LL] (h : Formalism.MainNotions.N.GoodO (Qp := ℚ_[l]) LL O) :
    (∀ x : LL, x ∈ Set.range (algebraMap O LL) ↔
      ((algebraMap ℚ_[l] LL).comp (algebraMap ℤ_[l] ℚ_[l])).IsIntegralElem x) ∧
    IsCompact (Set.range (algebraMap O LL)) ∧
    (∀ n : ℕ, Finite (O ⧸ Ideal.span {(l : O) ^ n})) ∧
    IsAdicComplete (Ideal.span {(l : O)}) O := by
  obtain ⟨⟨hD, hDVR, hFr⟩, hfd, hmt, htr, ho⟩ := h
  have := hD
  have := hDVR
  have := hFr
  have := hfd
  have := hmt
  have := htr
  have hinj : Function.Injective (algebraMap O LL) := IsFractionRing.injective O LL
  obtain ⟨d, e, he, he'⟩ := exists_coords (l := l) (LL := LL)
  obtain ⟨n, hb⟩ := bounded hinj ho e he he'
  have hpos : 0 < ‖(l : ℚ_[l])‖ ^ n :=
    pow_pos (norm_pos_iff.2 (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)) n
  have hsub : Set.range (algebraMap O LL) ⊆ {y : LL | ‖e y‖ ≤ 1 / ‖(l : ℚ_[l])‖ ^ n} := by
    intro y hy
    show ‖e y‖ ≤ 1 / ‖(l : ℚ_[l])‖ ^ n
    rw [le_div_iff₀ hpos, mul_comm]
    exact hb y hy
  have hcpt : IsCompact (Set.range (algebraMap O LL)) :=
    (isCompact_ball e he' _).of_isClosed_subset (isClosed_range ho) hsub
  exact ⟨fun x => ⟨fun hx => integral_of_bounded ho e n hb x hx, fun hx => mem_of_integral ho x hx⟩, hcpt,
    fun k => finite_quotient hinj ho hcpt k, adicComplete hinj ho hcpt⟩
end GlobalTheory.PowerImageOpen
