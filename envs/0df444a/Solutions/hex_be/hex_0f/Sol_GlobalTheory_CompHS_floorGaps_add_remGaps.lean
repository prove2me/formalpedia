-- Prove2me | solution 1 for GlobalTheory.CompHS.floorGaps_add_remGaps
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-05T03:14:00.265384+00:00
-- url     : https://prove2.me/submissions/f6a0b826-e433-4e7c-bc36-a73bb7e3bda6

import Mathlib
import Definitions.hex_80.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_TableDegreeElevenProduct
import Definitions.hex_e9.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHomogeneousCompIdeal
import Definitions.hex_fb.hex_17.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsResolProjSpace
import Definitions.hex_de.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueIsTanFrameOfIsEmpty
import Definitions.hex_7d.hex_36.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DenseInterior_23def473f6482931
import Definitions.hex_aa.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteFinrankLineBundleSectionsFiniteEtale
import Definitions.hex_51.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvRFrMapOfIsReduced
import Definitions.hex_30.hex_24.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LeastOrderBoundOfOrdTieTriv
import Definitions.hex_a7.hex_e9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BarCompSubsetClosure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompHS
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.CechPic GlobalTheory.TangentOrigin GlobalTheory.Vanishing GlobalTheory.Vanishing.H0 GlobalTheory.HermTools GlobalTheory.HilbertSamuel
open GlobalTheory.AllWt (Psi secZ exOf wtOf cuspOn latOn normOn petOn GoodOn suppOn LiesOn LiesOff)
open GlobalTheory.FlagMod (FlagCover FlagModel Frames frX ev)
open GlobalTheory.FlagTan (dimFlag psiSet TIx IsTanFrame)
open GlobalTheory.CompHt (hodgeWt uPrime)
variable {N : ℕ}
theorem solution (n : ℤ) (v : Fin N → ℤ) (a i : Fin N) :
    n * floorGaps a n v i + remGaps a n v i = v i - v a := by
  have key : ∀ m : ℕ, ∀ hm : m < N, ∑ k ∈ Finset.range m, gap v k = v ⟨0, by omega⟩ - v ⟨m, hm⟩ := by
    intro m
    induction m with
    | zero => intro hm; simp
    | succ m ih =>
      intro hm
      rw [Finset.sum_range_succ, ih (by omega), GlobalTheory.CompHS.gap, dif_pos hm]
      ring
  simp only [GlobalTheory.CompHS.floorGaps, GlobalTheory.CompHS.remGaps, GlobalTheory.CompHS.ofGaps,
    Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [key a a.isLt, key i i.isLt]
  ring
