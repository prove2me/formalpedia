-- Prove2me | solution 1 for GlobalTheory.ChowDegree.degree_eq_hilbertDegree_of_isChowForm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-07T18:53:32.473711+00:00
-- url     : https://prove2.me/submissions/1ef749fb-efd4-466b-9d71-90b0ab83d67c

import Mathlib
import Definitions.hex_63.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JoinCastSucc
import Definitions.hex_e1.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IrreducibleOfIrreducibleMap
import Definitions.hex_67.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChowFormIntExistsAndChowFormExists
import Definitions.hex_a0.hex_1b.Def_ReciprocityTheory_SemistableReduction_TorusL2CauchyInequality
import Definitions.hex_61.hex_29.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_FramedLatticeZeroCycleHeight
import Definitions.hex_f2.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeEqHilbertDegreeOfIsChowForm
import Theorems.hex_86.hex_01.Thm_GlobalTheory_ChowExists_degree_eq_hilbertDegree
import Theorems.hex_e9.hex_07.Thm_GlobalTheory_ChowExists_isHomogeneous_of_component
import Theorems.hex_ff.hex_e2.Thm_GlobalTheory_ChowHt_IsChowForm_isChowFormInt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open NumberField MvPolynomial ReciprocityTheory.MultiplicativeHeights GlobalTheory GlobalTheory.ChowHt GlobalTheory.Adelic GlobalTheory.HSCore GlobalTheory.HSChoice
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.ChowDegree
attribute [local instance] MvPolynomial.gradedAlgebra
namespace GlobalTheory.ChowDegree
theorem _root_.solution : ∀ (F : Type) [Field F] [CharZero F] (D N δ : ℕ) (I : Ideal (MvPolynomial (Fin N) F)) (f : MvPolynomial (Fin (D + 1) × Fin N) F), IsChowForm I D δ f → I.IsPrime → (∀ g ∈ I, ∀ n : ℕ, homogeneousComponent n g ∈ I) → δ = hilbertDegree I := by
  intro F _ _ D N δ I f hf hp hI
  haveI := hp
  exact GlobalTheory.ChowExists.degree_eq_hilbertDegree (GlobalTheory.ChowExists.isHomogeneous_of_component hI)
    hf.isChowFormInt
end GlobalTheory.ChowDegree
