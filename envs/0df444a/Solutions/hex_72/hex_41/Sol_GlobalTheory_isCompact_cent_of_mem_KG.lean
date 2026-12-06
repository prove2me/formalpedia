-- Prove2me | solution 1 for GlobalTheory.isCompact_cent_of_mem_KG
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:48:39.245484+00:00
-- url     : https://prove2.me/submissions/3b50f4af-77d9-4826-9a91-a8bb2601397e

import Definitions.hex_4f.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsMulCommutativeCentRealUJ
import Definitions.hex_ba.hex_87.Def_Formalism_RealPlaceAnalysis_SmoothOnGVIff
import Definitions.hex_af.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactCentOfMemKG
import Theorems.hex_b7.hex_a7.Thm_GlobalTheory_cent_subset_KG_of_regSS
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open MeasureTheory Set GlobalTheory.AutomorphicL2Unitary
open scoped ENNReal NNReal Topology Pointwise
noncomputable section
namespace GlobalTheory.Orb
section Orbital
variable {H : Type} [Group H]
end Orbital
end GlobalTheory.Orb
end
end
section
open MeasureTheory Set GlobalTheory.AutomorphicL2Unitary
open scoped ENNReal NNReal Topology Pointwise
noncomputable section
namespace GlobalTheory.Orb
section Orbital
variable {H : Type} [Group H]
variable [MeasurableSpace H]
variable {dh : Measure H} {γ : H} {dt : Measure (cent γ)} {f f' : H → ℂ} {c c' : ℂ}
variable [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
omit [MeasurableSpace H]
end Orbital
end GlobalTheory.Orb
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GlobalTheory.Orb
open Formalism.REAL (UJ KG toM toMK muK expG inG Jm Kset)
open scoped ContDiff
open GlobalTheory
theorem solution : ∀ (n : ℕ) (ε : Fin n → Bool) (k : UJ ε), k ∈ KG ε → IsRegSS (ujMat ε k) →
    IsCompact (cent k : Set (UJ ε)) := by
  intro n ε k hk hr
  have hK : IsCompact (KG ε : Set (UJ ε)) := by
    simpa [Subtype.range_coe] using (isCompact_univ (X := KG ε)).image continuous_subtype_val
  exact hK.of_isClosed_subset (isClosed_cent k) (cent_subset_KG_of_regSS hk hr)
