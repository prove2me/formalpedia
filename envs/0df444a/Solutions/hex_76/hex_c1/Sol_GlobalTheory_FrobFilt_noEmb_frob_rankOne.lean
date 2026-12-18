-- Prove2me | solution 1 for GlobalTheory.FrobFilt.noEmb_frob_rankOne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-17T23:37:00.555484+00:00
-- url     : https://prove2.me/submissions/d201f207-2657-4afc-b6f7-912518bfae45

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_c3.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZeroPresZeroMod
import Definitions.hex_1d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MemRangeOfForallHeightEqOneOfIsReflexive
import Definitions.hex_d3.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusPresentationExistsStatement
import Definitions.hex_89.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalModelFrobeniusNoEmbedding
import Theorems.hex_fe.hex_f8.Thm_GlobalTheory_FrobFilt_noEmb_pres
import Theorems.hex_e6.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_frob
import Theorems.hex_8c.hex_42.Thm_Formalism_HC_Der_frob
import Theorems.hex_fe.hex_c6.Thm_GlobalTheory_AdicColimit_IsAdicColimit_of_iso
import Theorems.hex_31.hex_f2.Thm_GlobalTheory_FrobFilt_NoEmb_of_iso
import Theorems.hex_fe.hex_68.Thm_GlobalTheory_FrobFilt_isFrob_iff
import Theorems.hex_3d.hex_01.Thm_GlobalTheory_GenericSectionBasis_HasBasis_of_iso
import Theorems.hex_48.hex_84.Thm_GlobalTheory_MulSplit_Descends_of_iso
import Theorems.hex_4e.hex_b3.Thm_GlobalTheory_PowerPullback_backward
import Theorems.hex_e2.hex_dd.Thm_GlobalTheory_PrimitiveOverField_Ac_of_iso
import Theorems.hex_34.hex_70.Thm_GlobalTheory_QCoh_IsFiniteQC_of_iso
import Theorems.hex_fc.hex_8b.Thm_GlobalTheory_QCoh_IsFlatOver_of_iso
import Theorems.hex_ac.hex_42.Thm_GlobalTheory_SecTwist_Bas_of_iso
import Theorems.hex_d8.hex_da.Thm_GlobalTheory_Serre_IsLinearPullback_of_iso
import Theorems.hex_c0.hex_98.Thm_GlobalTheory_T_frobenius_presentation_exists
import Theorems.hex_d6.hex_b1.Thm_GlobalTheory_VB_IsMaxSubDeg_of_iso
import Theorems.hex_d8.hex_45.Thm_GlobalTheory_VB_IsVB_of_iso
import Theorems.hex_6b.hex_7f.Thm_GlobalTheory_Vert_FiniteLenCoh_of_iso
import Theorems.hex_83.hex_04.Thm_GlobalTheory_Vert_FiniteLenTwists_of_iso


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open GlobalTheory GlobalTheory.Vert GlobalTheory.MixedLocalChains GlobalTheory.FrobFilt
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open GlobalTheory GlobalTheory.FrobFilt
open TopologicalSpace
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {B : GlobalTheory.Vert.Model O}
namespace GlobalTheory.FrobFilt
theorem _root_.solution : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (p : ℕ) [Fact p.Prime] [CharZero O] [CharP (ResidueField O) p] (B : GlobalTheory.Vert.Model O), GlobalTheory.IsNormalScheme B.X → ∀ (g : Γ(B.X, ⊤)), IsRootOfP p g p → ∀ R : Pres B, R.r = 1 → Kills g R.mod → NoEmb B ((frob p B).obj R.mod) := by
  intro O _ _ _ p _ _ _ B hB g hg R hR hk
  obtain ⟨R', hR'⟩ := GlobalTheory.T.frobenius_presentation_exists O p B g hg R hR hk
  obtain ⟨e⟩ := isFrob_iff.1 hR'
  exact (noEmb_pres hB R').of_iso e
end GlobalTheory.FrobFilt
