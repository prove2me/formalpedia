-- Prove2me | solution 1 for GlobalTheory.Published.CharCrysModel.met_and_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:20:53.742654+00:00
-- url     : https://prove2.me/submissions/12cd3f36-adbd-4e3d-ab66-ef758b49d756

import Mathlib
import Definitions.hex_88.hex_28.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__HeckeLAdicCharacterCrystalline_5325d36d0d7c123f
import Definitions.hex_98.hex_bb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__HeckeLAdicCharacterDeRham_3b9264f2cb74b969
import Definitions.hex_9b.hex_10.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ConclusionAbsPow_62651d105448ad37
import Definitions.hex_f4.hex_06.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoldsFinite_b44be22535f24c65
import Definitions.hex_f0.hex_85.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsSteinberg_c89f3f0c88ae6baa
import Definitions.hex_18.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WdParameterMonodromyZeroIffPotentiallyCrystallin
import Definitions.hex_0e.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLocalPrimeAinf
import Definitions.hex_84.hex_75.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__MetAndHolds_3f1fd4d8e9941b7a
import Theorems.hex_e4.hex_4a.Thm_GlobalTheory_HeckeGal_Model_absPow_isAbsPow
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_95.hex_95.Thm_GlobalTheory_MemLoc_exists_locPrime_tied
import Theorems.hex_9b.hex_20.Thm_GlobalTheory_Published_CharAboveModel_conclusion_absPow
import Theorems.hex_56.hex_5d.Thm_GlobalTheory_Published_CharAboveModel_hypotheses_met
import Theorems.hex_96.hex_e8.Thm_GlobalTheory_Published_CharWDModel_hypotheses_met
import Theorems.hex_e3.hex_00.Thm_GlobalTheory_Published_ParamAboveModel_hypotheses_met
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.BasicNotions Formalism.BasicNotions.Loc
open GlobalTheory.HeckeGal GlobalTheory.Pst GlobalTheory.TripleGal GlobalTheory.LocLanglands GlobalTheory.WeilDeligne GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.LocGL
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.CharCrysModel
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.Published.CharCrysModel
theorem _root_.solution (hA : GlobalArtinReciprocity) (ι : Qbar l ≃+* ℂ) (m : ℕ) (w : HeightOneSpectrum (𝓞 E))
    (hw : w ∈ placesOver E l) :
    ∃ (P : LocPrime l) (AI : LocAinf l P), Nonempty (LocTied l P AI) ∧ ∃ art : Ideles E →* Gab E Ω, IsGlobalArtin art ∧
      ∃ μ : G E Ω →* (Qbar l)ˣ, IsAlgPos (Model.absPow E m) (fun _ => (m : ℤ)) ∧ Continuous μ ∧
      IsLAdicOf art ι (Model.absPow E m) (fun _ => (m : ℤ)) μ ∧
      ∃ (A : ValuationSubring Ω), IsPlaceOver A w ∧ ∃ (LL : FinExt l)
        (Bw : LocBridge l E Ω (Dec (F := E) A) ↥(OL LL)), GlobalTheory.Pst.Induces Bw ∧ (Model.absPow E m).UnrAt w ∧
        IsCrysAt P Bw ((rk1 μ).comp (Dec (F := E) A).subtype) := by
  obtain ⟨P, AI, hT⟩ := GlobalTheory.MemLoc.exists_locPrime_tied l
  obtain ⟨art, ha⟩ := hA E Ω
  obtain ⟨μ, h1, h2, h3, A, h, LL, Bw, hj, -⟩ := CharAboveModel.hypotheses_met ι art ha m w hw
  exact ⟨P, AI, hT, art, ha, μ, h1, h2, h3, A, h, LL, Bw, hj, (Model.absPow_isAbsPow E m).1 w,
    (CharAboveModel.conclusion_absPow P AI hT ι art ha m μ h2 h3 A _ Bw).2.2.1⟩
end GlobalTheory.Published.CharCrysModel
