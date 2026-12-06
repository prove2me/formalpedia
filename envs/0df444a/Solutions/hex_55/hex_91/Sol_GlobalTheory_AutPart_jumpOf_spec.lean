-- Prove2me | solution 1 for GlobalTheory.AutPart.jumpOf_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T20:47:11.972398+00:00
-- url     : https://prove2.me/submissions/6777983a-1e9a-40ac-943c-f02af02c198d

import Mathlib
import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_43.hex_69.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AlgWeightContragredientExistsUnique
import Definitions.hex_1e.hex_90.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AlgebraicModularFormsIrreducibleDecompositionStatement
import Definitions.hex_7e.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GaloisFamilyLocalConditionStatement
import Definitions.hex_c0.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeEigensystemMultiplicitiesStatement
import Definitions.hex_79.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GaloisFamilyCrystallineWeightsStatement
import Definitions.hex_08.hex_66.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GaloisFamilyHeckeCompatibleStatement
import Definitions.hex_9b.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GaloisFamilyDeterminantStatement
import Definitions.hex_ff.hex_42.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GaloisFamilyIrreducibleStatement
import Definitions.hex_03.hex_72.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GaloisFamilyPolarizedStatement
import Definitions.hex_7b.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GaloisFamilyTraceFrobeniusStatement
import Definitions.hex_de.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SideRationalLevelData

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
namespace GlobalTheory.AutPart
theorem _root_.solution (a : ℕ) (z : ℂ) (h : ∃ n : ℤ, z = (n : ℂ) + ((a : ℂ) - 1) / 2) :
    ((GlobalTheory.AutPart.jumpOf a z : ℤ) : ℂ) = -z + ((a : ℂ) - 1) / 2 := by
  unfold GlobalTheory.AutPart.jumpOf
  rw [dif_pos h]
  conv_rhs => rw [h.choose_spec]
  push_cast; ring
end GlobalTheory.AutPart
