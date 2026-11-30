-- Prove2me | solution 1 for GlobalTheory.Proof.QuotientLengthInfimum.conclusion_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T06:03:36.902066+00:00
-- url     : https://prove2.me/submissions/f384a4ef-fc37-47b9-aff5-00493ce34577

import Mathlib
import Definitions.hex_44.hex_aa.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_BaseSizes
import Definitions.hex_58.hex_ba.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_SelmerSumLargePrime
import Definitions.hex_4e.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TieConclusion
import Theorems.hex_45.hex_89.Thm_GlobalTheory_Proof_QuotientLengthInfimum_div_le_iff_lengths
import Theorems.hex_81.hex_9d.Thm_GlobalTheory_Proof_QuotientLengthInfimum_ramLen_ne
import Theorems.hex_1e.hex_f4.Thm_GlobalTheory_Proof_QuotientLengthInfimum_vCC_eq
import Theorems.hex_6d.hex_8d.Thm_GlobalTheory_Proof_QuotientLengthInfimum_sPi_eq
import Theorems.hex_29.hex_2a.Thm_GlobalTheory_Proof_QuotientLengthInfimum_shaSum_eq
import Theorems.hex_b8.hex_97.Thm_GlobalTheory_Proof_QuotientLengthInfimum_vClass_eq
import Theorems.hex_ac.hex_70.Thm_GlobalTheory_Proof_QuotientLengthInfimum_epsQ_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N
open scoped ENNReal
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.QuotientLengthInfimum
open GlobalTheory.IndefiniteRowSideFullHecke
variable (D : D7) (i : D.nd.Loc)
namespace GlobalTheory.Proof.QuotientLengthInfimum
theorem _root_.solution (π : D.nd.X i) (ρ : GE D.nd →* GL (Fin D.R.r) (D.nd.O i)) :
    (BaseSizes.vCC D i π ≤ BaseSizes.sPi D i π ρ + BaseSizes.shaSum D i + BaseSizes.vClass D i + BaseSizes.epsQ D i) ↔
      SelmerSumLargePrime.ccLen D i π ≤ SelmerSumLargePrime.selLen D i ρ π + SelmerSumLargePrime.ramLen D i * SelmerSumLargePrime.shaSum D i +
        SelmerSumLargePrime.ramLen D i * (padicValNat (D.nd.l i) (hE D.host) : ℕ∞) + SelmerSumLargePrime.twistLen D i := by
  rw [vCC_eq, sPi_eq, shaSum_eq, vClass_eq, epsQ_eq]
  exact div_le_iff_lengths _ _ _ _ _ _ (ramLen_ne D i).1 (ramLen_ne D i).2
end GlobalTheory.Proof.QuotientLengthInfimum
