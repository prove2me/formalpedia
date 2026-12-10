-- Prove2me | solution 1 for GlobalTheory.ShareOn.ArchOne.upper
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-10T09:48:40.574379+00:00
-- url     : https://prove2.me/submissions/f337c949-dbe4-47cc-bddf-2611fd21e5d0

import Mathlib
import Definitions.hex_fb.hex_ad.Def_Development_AbelianVarietyTheory_BlockTheory_PoincareCuspForms_TwoLevelLogarithm
import Definitions.hex_8d.hex_da.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_Generic
import Definitions.hex_0c.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BadElt
import Definitions.hex_70.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormNegCmConstantEqAtAllEmbeddings
import Definitions.hex_f0.hex_a9.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_SingleIndexPlacesAreTwisted
import Definitions.hex_b0.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsMulNe
import Definitions.hex_7c.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ArchAtEmptyOfRhoZero
import Definitions.hex_73.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_JetInj
import Definitions.hex_ee.hex_8f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_CountJet
import Definitions.hex_c3.hex_af.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsArchOne
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_b3.hex_c4.Thm_GlobalTheory_DegreeGrowth_upper
import Theorems.hex_61.hex_bb.Thm_GlobalTheory_LiftsToDetOne_upper
import Theorems.hex_fc.hex_d2.Thm_GlobalTheory_LiftsToSymplectic_upper
import Theorems.hex_06.hex_f9.Thm_GlobalTheory_UpperModel_upper
import Theorems.hex_55.hex_0b.Thm_GlobalTheory_VolFin_upper


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField Module ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.IndefiniteRowSideFullHecke.FrameWeightGapBounds
open GlobalTheory GlobalTheory.ShareOn
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} {U C : Type} [Group U] [MulAction U C]
namespace GlobalTheory.ShareOn
namespace ArchOne
theorem _root_.solution {X : Data E r} {L Fp : Wt X.Ψ r} {T : ℕ} (h : ArchOne X L Fp T) :
    ∃ (Xa : ArchInM X) (Fl : FlatM X Xa), Xa.L = L ∧ Xa.Fp = Fp ∧ Xa.T = T ∧ GlobalTheory.Shares.Margins X Xa ∧
      ∀ (m : ℕ) (f : Fin m → Frame X.Ψ r → ℂ), (∀ q, f q ∈ X.SS (Fp + T • L)) →
        (∀ u : Fin m → ℂ, (∀ x ∈ X.dom, ∑ q, u q * f q x = 0) → u = 0) →
        m ≤ Fl.δ * (T + 2 * ReciprocityTheory.ChartRestriction.G.AR.Inst.nd X + 6).choose (ReciprocityTheory.ChartRestriction.G.AR.Inst.nd X) := by
  obtain ⟨Xa, rfl, rfl, rfl, hm, ⟨Fl⟩⟩ := h
  exact ⟨Xa, Fl, rfl, rfl, rfl, hm, fun m f hf hi => GlobalTheory.UpperModel.upper E r X Xa Fl m f (fun q => (hf q).1) hi⟩
end ArchOne
end GlobalTheory.ShareOn
