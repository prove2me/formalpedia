-- Prove2me | solution 1 for GlobalTheory.ZonalUnique.genVal_top_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:37:35.410591+00:00
-- url     : https://prove2.me/submissions/2a31b860-e83e-463e-b108-fe3a5d2a220b

import Mathlib
import Definitions.hex_90.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCoType
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_f2.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsParahoricAndIntegralGLDoubleCosetRepsStatement
import Definitions.hex_55.hex_9d.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SatakeTrivialRangeBound
import Definitions.hex_de.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsBorelSphericalFunctionStatement
import Definitions.hex_6e.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SumBorelSphericalDoubleCosetRepsMulStatement
import Definitions.hex_b1.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SumBorelSphericalOverDiagonalDoubleCosetRepsStatement
import Definitions.hex_7c.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SatakeSubsetSumStatement
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ZonalIntBiInvariantStatement
import Definitions.hex_f9.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ZonalIntOneEqOneStatement
import Definitions.hex_24.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ZonalIntEigStatement
import Definitions.hex_f2.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CartanAntitoneStatement
import Definitions.hex_16.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CartanDecompositionDominanceLocalFieldStatement
import Definitions.hex_29.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CartanDecompositionDominanceOrderStatement
import Definitions.hex_83.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BiInvariantEigenfunctionEqMulZonalSpherical

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory ValuativeRel Matrix GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Doubling GlobalTheory.GLDoubling GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection GlobalTheory.ZonalCellDecomposition GlobalTheory.SatakeBound GlobalTheory.ParHecke
open GlobalTheory GlobalTheory.ZonalUnique
theorem solution (q N : ℕ) (α : Fin N → ℂˣ) : genVal q 0 N (Finset.univ.val.map α) N ≠ 0 := by
  simp only [genVal, Nat.sub_self, mul_zero, zero_mul, add_zero, pow_zero, one_mul, Multiset.map_map]
  have e : (Multiset.map ((fun b : ℂˣ => (b : ℂ)) ∘ α) Finset.univ.val).esymm N = ∏ i, (α i : ℂ) := by
    rw [Finset.esymm_map_val]
    have : (Finset.univ : Finset (Fin N)).powersetCard N = {Finset.univ} := by
      simpa using Finset.powersetCard_self (Finset.univ : Finset (Fin N))
    rw [this, Finset.sum_singleton]; rfl
  rw [e, Finset.prod_ne_zero_iff]
  exact fun i _ => (α i).ne_zero
