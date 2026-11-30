-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Jp.AvgRes.avgK_res
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:29:46.336132+00:00
-- url     : https://prove2.me/submissions/53f5b745-b893-428a-8151-bea3b76f3295

import Mathlib
import Definitions.hex_db.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JpUnif
import Definitions.hex_22.hex_60.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformBoundednessStatement
import Definitions.hex_e6.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AverageOverMaximalCompactResidue
import Theorems.hex_0c.hex_a9.Thm_GlobalTheory_CompanionTheory_Jp_AvgRes_avg_of_surjective
import Theorems.hex_3e.hex_66.Thm_GlobalTheory_CompanionTheory_Jp_AvgRes_resK_surjective
import Theorems.hex_4d.hex_3c.Thm_GlobalTheory_CompanionTheory_Jp_AvgRes_level_square_congruence_le_reduction_ker
import Theorems.hex_d3.hex_a8.Thm_GlobalTheory_CompanionTheory_Jp_Unif_finite_quotient_level_square_congruence


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Jp GlobalTheory.CompanionTheory.Jp.AvgRes
variable {O : Type} [CommRing O] [IsLocalRing O]
namespace GlobalTheory.CompanionTheory.Jp.AvgRes
theorem _root_.solution : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Fintype (IsLocalRing.ResidueField O)]
    (n : ℕ) (ϖ : O), Irreducible ϖ → ∀ f : GL (Ix n) (IsLocalRing.ResidueField O) → ℂ,
      avgK ϖ (fun κ => f (resK κ)) = sumG f / (Nat.card (GL (Ix n) (IsLocalRing.ResidueField O)) : ℂ) := by
  intro O _ _ _ _ n ϖ hϖ f
  have hm : ϖ ∈ IsLocalRing.maximalIdeal O :=
    (IsLocalRing.mem_maximalIdeal ϖ).mpr hϖ.not_isUnit
  haveI : (Gam2 (n := n) ϖ).Normal := MonoidHom.normal_ker _
  haveI : Finite (GL (Ix n) O ⧸ Gam2 (n := n) ϖ) := GlobalTheory.CompanionTheory.Jp.Unif.finite_quotient_level_square_congruence n hϖ
  exact avg_of_surjective (Gam2 ϖ) resK (resK_surjective n) (level_square_congruence_le_reduction_ker n hm) f
end GlobalTheory.CompanionTheory.Jp.AvgRes
