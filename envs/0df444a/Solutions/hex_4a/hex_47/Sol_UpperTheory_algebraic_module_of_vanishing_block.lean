-- Prove2me | solution 1 for UpperTheory.algebraic_module_of_vanishing_block
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T06:39:07.823646+00:00
-- url     : https://prove2.me/submissions/d065a087-3612-4ae9-988e-a566c438ff49

import Definitions.hex_ba.hex_60.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_FormsFiniteness_OrderedCechToCatCochainsOneApplyValueAtSubset
import Definitions.hex_13.hex_f9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_AlgModQuantumDetLeviBlocksOfParabolic
import Definitions.hex_67.hex_ce.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_AlgModBotOfMemAdjoinCommuting
import Definitions.hex_fb.hex_53.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_QdetGeneratesUniversalEnvelopingCentre
import Definitions.hex_9e.hex_5d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_GenGlRelationsAndCommuteOfIsLie
import Definitions.hex_29.hex_fa.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_UActionMemUnipotentInvariant
import Definitions.hex_c4.hex_d5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ArchExpSingleUnipotentEmbedding
import Definitions.hex_1e.hex_6f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_AlgebraicModuleOfVanishingBlock
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_f3.hex_fe.Thm_GlobalTheory_UnitaryTransvection_gen
import Theorems.hex_86.hex_7e.Thm_GroundTheory_Automorphic_AutomorphicForm_IsSmoothKZ_uAction
import Theorems.hex_79.hex_9c.Thm_GroundTheory_Automorphic_AutomorphicForm_isExpLieAlgebra
import Theorems.hex_34.hex_b1.Thm_UpperTheory_V_Af_Fin_Zc_comm
import Theorems.hex_e5.hex_45.Thm_UpperTheory_V_Af_Fin_gen_mem
import Theorems.hex_a9.hex_c4.Thm_UpperTheory_V_Af_Fin_isLie_lam
import Theorems.hex_da.hex_2d.Thm_UpperTheory_V_Af_Fin_uAction_mem_Zc
import Theorems.hex_0c.hex_fb.Thm_UpperTheory_algMod_bot_of_mem_adjoin_commuting
import Theorems.hex_f3.hex_14.Thm_UpperTheory_algMod_quantumDet_leviBlocks_of_parabolic
import Theorems.hex_d3.hex_3c.Thm_UpperTheory_archExp_single_unipotent_embedding
import Theorems.hex_b1.hex_7e.Thm_UpperTheory_gen_glRelations_and_commute_of_isLie
import Theorems.hex_23.hex_27.Thm_UpperTheory_qdet_generates_universalEnveloping_centre
import Theorems.hex_6a.hex_e4.Thm_UpperTheory_uAction_mem_unipotentInvariant


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.mixedEmbedding Matrix MeasureTheory GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm UpperTheory.V.Af.Fin
open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing
namespace UpperTheory
theorem _root_.solution :
    ∀ (K : Type) [Field K] [NumberField K] (r s : ℕ) (S : Submodule ℂ (archSmooth K (r + s))), S ≤ NInv K (r + s) r → Centre S → ∀ (ι : Type) [Fintype ι] (D : Idem (mixedSpace K) ι) (τ : ι) (u : ℂ), AlgMod S (Van K r s) (archCapBlock D (e1 r s) τ u) ∧ AlgMod S (Van K r s) (archCapBlock D (e2 r s) τ u) := by
  intro K _ _ r s S hS hC ι _ D τ u
  have hrel : Formalism.REAL.GlRel (gen D (lam K (r + s)) τ) :=
    (UpperTheory.gen_glRelations_and_commute_of_isLie _ ι (r + s) _ D (lam K (r + s)) (isLie_lam K (r + s))).1 τ
  have hW : ∀ p q, ∀ x ∈ NInv K (r + s) r, gen D (lam K (r + s)) τ p q x ∈ NInv K (r + s) r := fun p q =>
    gen_mem D (lam K (r + s)) τ p q (carry (NInv K (r + s) r) (NInv K (r + s) r))
      fun y x hx => UpperTheory.uAction_mem_unipotentInvariant K (r + s) r _ x hx
  have hZ : ∀ (p : Fin r) (q : Fin s), ∀ x ∈ NInv K (r + s) r,
      gen D (lam K (r + s)) τ (Fin.castAdd s p) (Fin.natAdd r q) x ∈ Van K r s := fun p q =>
    gen_mem D (lam K (r + s)) τ _ _ (carry (NInv K (r + s) r) (Van K r s))
      fun y x hx => UpperTheory.archExp_single_unipotent_embedding K r s p q y x hx
  have hq : ∀ v, AlgMod S ⊥ (Formalism.REAL.qdet (gen D (lam K (r + s)) τ) v) := fun v => by
    refine UpperTheory.algMod_bot_of_mem_adjoin_commuting _ S (uAction '' ((isExpLieAlgebra K (r + s)).centerU : Set (UEnv K (r + s)))) ?_ ?_ _
      (UpperTheory.qdet_generates_universalEnveloping_centre K (r + s) ι D τ v)
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      exact Zc_comm (uAction_mem_Zc hx) (uAction_mem_Zc hy)
    · rintro _ ⟨z, hz, rfl⟩
      exact hC z hz
  exact UpperTheory.algMod_quantumDet_leviBlocks_of_parabolic _ r s (gen D (lam K (r + s)) τ) hrel (NInv K (r + s) r) (Van K r s) S hS hW hZ hq u
end UpperTheory
