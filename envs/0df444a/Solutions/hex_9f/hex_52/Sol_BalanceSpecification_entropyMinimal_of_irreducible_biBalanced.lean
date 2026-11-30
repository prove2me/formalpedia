-- Prove2me | solution 1 for BalanceSpecification.entropyMinimal_of_irreducible_biBalanced
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T03:19:19.56804+00:00
-- url     : https://prove2.me/submissions/6744c987-60a2-44d2-895f-67e00e081629

module
public import Definitions.hex_8f.hex_46.Def_BalanceSpecificaton_GibbsExistence
public import Definitions.hex_6e.hex_ea.Def_BalanceSpecificaton_GibbsErgodic
public import Definitions.hex_59.hex_64.Def_BalanceSpecificaton_GibbsEntropyMinimal
public import Definitions.hex_3a.hex_24.Def_BalanceSpecificaton_Specification
public import Definitions.hex_e5.hex_39.Def_BalanceSpecificaton_Synchronization
public import Definitions.hex_23.hex_4b.Def_BalanceSpecificaton_MainEquivalence
public import Theorems.hex_e4.hex_e1.Thm_BalanceSpecification_IsGibbsMeasure_ergodic
public import Theorems.hex_7a.hex_f2.Thm_BalanceSpecification_entropyMinimal_of_ergodic_gibbs
public import Theorems.hex_c5.hex_2e.Thm_BalanceSpecification_exists_invariantGibbs_of_biBalanced


set_option autoImplicit true
@[expose] public section
public section
open BalanceSpecification
open MeasureTheory
variable {A : Type*} [Fintype A] [TopologicalSpace A] [DiscreteTopology A]
  [MeasurableSpace A] [BorelSpace A] {X : ShiftSpace A}
namespace BalanceSpecification
theorem _root_.solution (hX : X.carrier.Nonempty)
    (hirr : Irreducible X) (hB : BiBalanced (language X)) : EntropyMinimal X := by
  obtain ⟨μ, hG⟩ := exists_invariantGibbs_of_biBalanced hX hB
  exact entropyMinimal_of_ergodic_gibbs hX hG (hG.ergodic hirr)
end BalanceSpecification
