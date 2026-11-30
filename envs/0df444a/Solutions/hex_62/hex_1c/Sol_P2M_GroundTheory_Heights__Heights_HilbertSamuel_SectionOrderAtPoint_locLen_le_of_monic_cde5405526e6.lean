-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionOrderAtPoint_locLen_le_of_monic_cde5405526e6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:46:13.753147+00:00
-- url     : https://prove2.me/submissions/c33f0283-8144-412c-b772-7a0c1a99cba0

import Mathlib
import Definitions.hex_87.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionOrderAtPoint
import Definitions.hex_a8.hex_ee.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLocalRep
import Definitions.hex_b2.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_CoordinateIdeals_MemMCoordIdealOfAevalEqZero
import Definitions.hex_fa.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_MemDivSuppOfDivCycleNeZero
import Definitions.hex_33.hex_cd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionOrderAtPoint
import Theorems.hex_f1.hex_e4.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionOrderAtPoint_mulIdeal_injective_4b3a97f758e9
import Theorems.hex_57.hex_09.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionOrderAtPoint_mulIdeal_exact_314319f3e3e6
import Theorems.hex_c3.hex_47.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionOrderAtPoint_locLen_le_of_surjective_39fb390af4d8
import Theorems.hex_be.hex_a7.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionOrderAtPoint_locLen_pow_ne_top_3cf4802133d8
import Theorems.hex_eb.hex_fb.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionOrderAtPoint_pow_mem_powIdeal_94d63141df21
import Theorems.hex_f8.hex_5a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionOrderAtPoint_mul_powIdeal_le_4bc96e61f4a4
import Theorems.hex_97.hex_6a.Thm_ReciprocityTheory_ChartRestriction_G_AI_locLen_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.SectionOrderAtPoint
universe v
variable {R : Type*} [CommRing R]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.SectionOrderAtPoint
theorem _root_.solution {W : Ideal R} (hW : W.IsPrime) {a b : R} (ha : a ∉ W) (hb : b ∉ W)
    (p : PrimeSpectrum R) {n : ℕ} (c : ℕ → R)
    (hrel : a ^ (n + 1) + ∑ j ∈ Finset.range (n + 1), c j * a ^ j * b ^ (n + 1 - j) ∈ W)
    (hfin : locLen (R ⧸ (W ⊔ Ideal.span {b})) p ≠ ⊤) :
    locLen (R ⧸ (W ⊔ Ideal.span {b})) p ≤ locLen (R ⧸ (W ⊔ Ideal.span {a})) p := by
  set I := powIdeal a b n
  have hA := locLen_add (mulIdeal W I a) (Submodule.factor (sup_mul_le W I a))
    (mulIdeal_injective hW I ha) (Submodule.factor_surjective _) (mulIdeal_exact W I a) p
  have hB := locLen_add (mulIdeal W I b) (Submodule.factor (sup_mul_le W I b))
    (mulIdeal_injective hW I hb) (Submodule.factor_surjective _) (mulIdeal_exact W I b) p
  have hle : W ⊔ Ideal.span {a} * I ≤ W ⊔ Ideal.span {b} * I :=
    sup_le le_sup_left (mul_powIdeal_le c hrel)
  have h1 := locLen_le_of_surjective (Submodule.factor hle) (Submodule.factor_surjective hle) p
  have hI : W ⊔ Ideal.span {b ^ n} ≤ W ⊔ I :=
    sup_le_sup_left ((Ideal.span_singleton_le_iff_mem _).mpr (pow_mem_powIdeal a b n)) W
  have h2 := locLen_le_of_surjective (Submodule.factor hI) (Submodule.factor_surjective hI) p
  have hIfin : locLen (R ⧸ (W ⊔ I)) p ≠ ⊤ :=
    ne_top_of_le_ne_top (locLen_pow_ne_top hW hb p hfin n) h2
  rw [hA, hB] at h1
  exact (ENat.add_le_add_iff_left hIfin).mp h1
end GroundTheory.Heights₂.Heights.HilbertSamuel.SectionOrderAtPoint
