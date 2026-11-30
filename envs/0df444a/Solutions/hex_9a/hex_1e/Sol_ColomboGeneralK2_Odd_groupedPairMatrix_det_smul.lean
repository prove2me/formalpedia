-- Prove2me | solution 1 for ColomboGeneralK2.Odd.groupedPairMatrix_det_smul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:45:47.440228+00:00
-- url     : https://prove2.me/submissions/1b4ad2cf-a3ca-4ee4-8aec-5fa4264d5625

import Definitions.hex_3a.hex_03.Def_ColomboGeneralK2_OddMVP1Signatures
import Definitions.hex_fb.hex_82.Def_ColomboGeneralK2_OddDeBruijnFinite
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Analysis.Convex.Measure
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Definitions.hex_fa.hex_5d.Def_ColomboGeneralK2_OddOrderedChamber
import Theorems.hex_23.hex_99.Thm_ColomboGeneralK2_Odd_selectedPairMatrix_det_smul
import Theorems.hex_9c.hex_af.Thm_ColomboGeneralK2_Odd_groupedPairMatrix_det


set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
open MeasureTheory
open scoped BigOperators Pointwise
noncomputable section
namespace ColomboGeneralK2.Odd
theorem _root_.solution {m : Nat} {I R : Type*} [CommRing R]
    (Z : I → Fin (2 * m) → Fin 2 → R) (t : Fin m → I)
    (σ : Equiv.Perm (Fin m)) :
    (groupedPairMatrix Z (σ • t)).det = (groupedPairMatrix Z t).det := by
  rw [groupedPairMatrix_det, groupedPairMatrix_det,
    selectedPairMatrix_det_smul]
end ColomboGeneralK2.Odd
