-- Prove2me | solution 1 for P2M_GroundTheory_Arith_SchemeCoh_ChowGraph_g_restrict__U_19ff9f3e42dc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:41:51.332197+00:00
-- url     : https://prove2.me/submissions/3f3b6f0a-a0c5-4a2b-90d2-f1b3fc621184

import Mathlib
import Definitions.hex_a2.hex_76.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ChowProduct
import Definitions.hex_c3.hex_4a.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_SchemeImage
import Definitions.hex_1a.hex_98.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ChowGraph

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
universe u
noncomputable section
open GroundTheory.Arith.SchemeCoh.ChowGraph
variable {A : Type u} [CommRing A] {X : Scheme.{u}} (s : X ⟶ Spec (.of A))
  {k : ℕ} (n : Fin (k + 1) → ℕ) (U : Fin (k + 1) → X.Opens)
  (c : ∀ i, (U i).toScheme ⟶ (ProjSpace.stdOpen A (n i) 0).toScheme)
  (hc : ∀ i, c i ≫ (ProjSpace.stdOpen A (n i) 0).ι ≫ ProjSpace.toSpecBase A (n i) = (U i).ι ≫ s)
variable [IsProper (ProjSpace.mpStr A k n)]
variable [QuasiCompact (g s n U c hc)]
omit [IsProper (ProjSpace.mpStr A k n)] [QuasiCompact (g s n U c hc)]
namespace GroundTheory.Arith.SchemeCoh.ChowGraph
theorem _root_.solution (i : Fin (k + 1)) :
    (g s n U c hc ∣_ (pullback.fst s (ProjSpace.mpStr A k n) ⁻¹ᵁ U i)) ≫ αU s n U i =
      (g s n U c hc ∣_ (pullback.fst s (ProjSpace.mpStr A k n) ⁻¹ᵁ U i)) ≫ βU s n U c i := by
  have hinc : (g s n U c hc ∣_ (pullback.fst s (ProjSpace.mpStr A k n) ⁻¹ᵁ U i)) ≫
      (pullback.fst s (ProjSpace.mpStr A k n) ∣_ U i) =
      (g s n U c hc ⁻¹ᵁ (pullback.fst s (ProjSpace.mpStr A k n) ⁻¹ᵁ U i)).ι ≫
        X.homOfLE (iInf_le U i) := by
    rw [← cancel_mono (U i).ι, Category.assoc, morphismRestrict_ι, morphismRestrict_ι_assoc,
      g_fst, Category.assoc, Scheme.homOfLE_ι]
  rw [αU, βU, morphismRestrict_ι_assoc, reassoc_of% hinc, g_snd_assoc, gP_pr]
end GroundTheory.Arith.SchemeCoh.ChowGraph
