-- Prove2me | solution 1 for Formalism.L2.G.Cmp.approx_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T00:45:47.84085+00:00
-- url     : https://prove2.me/submissions/53731aef-0b88-4405-bf4f-28f3fd88fff1

import Definitions.hex_3a.hex_36.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_MRatSpanOfE
import Definitions.hex_82.hex_73.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_MRatSpanOfWeak
import Theorems.hex_ae.hex_28.Thm_Formalism_L2_G_Cmp_den_mat
import Theorems.hex_b3.hex_99.Thm_Formalism_L2_G_Cmp_colSpan_mul_unit
import Theorems.hex_32.hex_e0.Thm_Formalism_L2_G_Cmp_det_one_add_unit
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Cmp
open Formalism.MainNotions.G Formalism.MainNotions.G.LatticeSystems
variable {W Qq : Type} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [Field Qq] [Algebra W Qq]
  [IsFractionRing W Qq] {k : ℕ}
namespace Formalism.L2.G.Cmp
theorem _root_.solution (π : W) (hπ : Irreducible π) (g : Matrix (Fin k) (Fin k) Qq) (hg : IsUnit g.det) :
    ∃ N : ℕ, ∀ N', N ≤ N' → ∀ (A : Matrix (Fin k) (Fin k) Qq) (C : Matrix (Fin k) (Fin k) W),
      A = g + algebraMap W Qq π ^ N' • C.map (algebraMap W Qq) → colSpan W A = colSpan W g ∧ IsUnit A.det := by
  obtain ⟨N, H, hH⟩ := den_mat π hπ g⁻¹
  refine ⟨N + 1, fun N' hN A C hA => ?_⟩
  have hU : IsUnit (1 + π • (π ^ (N' - (N + 1)) • (H * C))).det := det_one_add_unit π hπ _
  have hAU : A = g * (1 + π • (π ^ (N' - (N + 1)) • (H * C))).map (algebraMap W Qq) := by
    rw [hA, Matrix.map_add _ (map_add _), Matrix.map_one _ (map_zero _) (map_one _),
      Matrix.map_smul' _ _ _ (map_mul _), Matrix.map_smul' _ _ _ (map_mul _), Matrix.map_mul, map_pow, ← hH,
      Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      ← Matrix.mul_assoc, Matrix.mul_nonsing_inv g hg, Matrix.one_mul, smul_smul, smul_smul]
    congr 2
    rw [← pow_succ', ← pow_add]
    congr 1
    omega
  refine ⟨by rw [hAU]; exact colSpan_mul_unit g _ hU, ?_⟩
  rw [hAU, Matrix.det_mul]
  refine hg.mul ?_
  have h2 : ((1 + π • (π ^ (N' - (N + 1)) • (H * C))).map (algebraMap W Qq)).det =
      algebraMap W Qq (1 + π • (π ^ (N' - (N + 1)) • (H * C))).det := by
    rw [RingHom.map_det]; rfl
  rw [h2]
  exact hU.map _
end Formalism.L2.G.Cmp
