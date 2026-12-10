-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.TC.TwModel.scal_prX
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T11:18:26.083174+00:00
-- url     : https://prove2.me/submissions/563a8a23-d18e-4b34-bb0b-5293c9b12241

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_e7.hex_93.Def_Formalism_LocalToGlobal_Columns_KOneCharacterTrivialNearOne
import Definitions.hex_16.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ProdAbsNormDivsDvd
import Definitions.hex_78.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsTwIffCanonEq
import Definitions.hex_93.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsOkPins
import Definitions.hex_57.hex_01.Def_Formalism_LocalToGlobal_Columns_ChainTwKer
import Definitions.hex_d6.hex_98.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertAtLeCongN
import Definitions.hex_26.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinAfMemIntUIff
import Definitions.hex_d9.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TwistedLevelExtension
import Theorems.hex_77.hex_16.Thm_GlobalTheory_Mem_Col2_TC_TwModel_scal_scl
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_a9.hex_74.Thm_Formalism_L2_Col_IsOver_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_e2.hex_86.Thm_GlobalTheory_ThetaConj_IsLat_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.TC.TwModel
open NumberField IsDedekindDomain _root_.Formalism.BasicNotions _root_.Formalism.L2.Col _root_.Formalism.L2.DIV
variable {E : Type} [Field E] [NumberField E] [StarRing E] (P : HeightOneSpectrum (𝓞 E))
namespace GlobalTheory.Mem.Col2.TC.TwModel
theorem _root_.solution {n c kj q : ℕ} (hc : c = 0) {u : E} (h0 : u ≠ 0) (hu : P.valuation E u = 1) :
    LinearEquiv.smulOfNeZero E (Sp E n) u h0 ∈ Loc.prX (Loc.Cbe (LocE.JQ P q kj n c) 1) := by
  subst hc
  refine ⟨LinearEquiv.smulOfNeZero E (Sp E (n + 0)) u h0, ⟨mem_R1_zero _, ?_⟩, fun x => ?_⟩
  · show (MulAut.conj (1 : Sp E (n + 0) ≃ₗ[E] Sp E (n + 0))⁻¹) _ ∈ LocE.JQ P q kj n 0
    rw [inv_one, map_one]
    exact ⟨scal_std P h0 hu, scal_scl P q _ h0 hu⟩
  · show u • Loc.inX E n 0 x = Loc.inX E n 0 (u • x)
    rw [map_smul]
end GlobalTheory.Mem.Col2.TC.TwModel
