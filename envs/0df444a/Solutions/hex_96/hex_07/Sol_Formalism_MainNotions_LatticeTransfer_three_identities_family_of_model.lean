-- Prove2me | solution 1 for Formalism.MainNotions.LatticeTransfer.three_identities_family_of_model
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:42:51.410604+00:00
-- url     : https://prove2.me/submissions/75a513f3-70ed-4e62-87d0-6b09ddd5c132

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_52.hex_7f.Def_Formalism_DegreeFormula_FlagDegFormula
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_99.hex_c7.Def_Formalism_SharpRestriction_Divisibility_PrinLevClass
import Definitions.hex_c9.hex_08.Def_Formalism_SharpRestriction_Divisibility_LatticeTransfer
import Theorems.hex_20.hex_21.Thm_Formalism_MainNotions_LatticeTransfer_three_identities_of_model_independence

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MvPolynomial Finset
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.LatticeTransfer
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.DegreeFormula
namespace Formalism.MainNotions.LatticeTransfer
theorem _root_.solution {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (PL : DIV.Align.PrinLevF Fm) (TF : LocF Fm)
    (h : ThreeIdentitiesOnModelFamily Fm PL TF) (ht : ModIndF Fm PL TF) :
    ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x) S κ, HidaSetting (Fm.D x i) (Fm.X x i) S κ → DIV.Align.LevB (PL x hx i) κ →
      adm6 (Fm.D x i) (Fm.X x i) (TF x hx i) S κ :=
  fun x hx i S κ hs hB => three_identities_of_model_independence _ _ _ _ _ (h x hx i S κ hs hB) (ht x hx i S κ hs hB)
end Formalism.MainNotions.LatticeTransfer
