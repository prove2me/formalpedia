-- Prove2me | solution 1 for GlobalTheory.T.stable_basis_nonvanishing_closed_point
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-09T18:42:57.98952+00:00
-- url     : https://prove2.me/submissions/8c510ef5-9d74-4c79-a810-c43395db0912

import Mathlib
import Definitions.hex_65.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StableBasisNonvanishingClosedPoint
import Definitions.hex_d1.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegralCharts
import Definitions.hex_09.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StableBasisNonvanishingClosedPointStatement
import Theorems.hex_35.hex_9f.Thm_GlobalTheory_AmpleSpan_IsRatio_basicOpen
import Theorems.hex_ce.hex_46.Thm_GlobalTheory_IntFam_exists_closed_mem_basicOpen_of_stableBasis
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.LN GlobalTheory.TorRef GlobalTheory.IntegralCombination GlobalTheory.UU Formalism.L2.Pj
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.IntFam
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R] (D : DegPre R) (k : ℕ) (α : D.X) (m : ℕ)
    (b : Fin m → SecAb D k α), GlobalTheory.IntFam.StableBasis D k α b → ∀ c : Fin m → R, (∃ i, c i ∉ maximalIdeal R) →
      ∃ (j : Fin 4 → D.P.L.ι) (y : D.P.A.left), D.P.A.hom y = closedPoint R ∧
        y ∈ D.P.A.left.basicOpen ((∑ i, c i • b i).f j) := by
  first | exact @GlobalTheory.IntFam.exists_closed_mem_basicOpen_of_stableBasis | exact GlobalTheory.IntFam.exists_closed_mem_basicOpen_of_stableBasis | (intros; apply GlobalTheory.IntFam.exists_closed_mem_basicOpen_of_stableBasis <;> assumption)
end _root_.GlobalTheory.T
