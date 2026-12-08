-- Prove2me | solution 1 for GlobalTheory.SepPer.Model.exists_base
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-08T05:42:37.665193+00:00
-- url     : https://prove2.me/submissions/3fccf9b1-da0b-47ea-8a45-f29ad77d5b18

import Mathlib
import Definitions.hex_f6.hex_16.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_DepthPays
import Definitions.hex_be.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffSetIntegralNat
import Definitions.hex_1e.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RowBesZeroE
import Definitions.hex_11.hex_90.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_DecayAtOfPos
import Theorems.hex_01.hex_bb.Thm_GlobalTheory_SepPer_Model_decayAt_of_pos
import Theorems.hex_92.hex_54.Thm_GlobalTheory_SepPer_Model_exists_pack
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.Grow
open GlobalTheory.ChainFr GlobalTheory.SepRows Matrix
open scoped TensorProduct InnerProductSpace
open GlobalTheory GlobalTheory.SepPer GlobalTheory.SepPer.Model
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.SepPer.Model
theorem _root_.solution {Y V : HSp D} (d : HermitianOrthogonalExtensionData Y V 1 1) {S : D.what₂.Tau → SPar} {S' : D.what₂.Tau → SPar} (M₀ : DSModel Y S')
    (M : DSModel V S) (hε : ∀ τ i, M.ε τ i = true) : ∃ p : Pack M₀ M, p.Base d ∧ KDecay M p.v₀ ∧ ∀ τ, p.v₀ τ ≠ 0 := by
  obtain ⟨p, h1, h2, h3, h4⟩ := exists_pack d M₀ M
  exact ⟨p, ⟨h1, h2, fun τ => ⟨(h3 τ).1, decayAt_of_pos M τ (hε τ) _ _ _⟩, h4⟩,
    fun τ => ⟨(h3 τ).1, fun a _ => decayAt_of_pos M τ (hε τ) _ _ _⟩, fun τ => (h3 τ).2⟩
end GlobalTheory.SepPer.Model
