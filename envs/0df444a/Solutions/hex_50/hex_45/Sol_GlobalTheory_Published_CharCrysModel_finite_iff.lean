-- Prove2me | solution 1 for GlobalTheory.Published.CharCrysModel.finite_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:20:51.561483+00:00
-- url     : https://prove2.me/submissions/ee3ee04b-3b9b-4e2f-9400-6d35df37d3d5

import Mathlib
import Definitions.hex_88.hex_28.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__HeckeLAdicCharacterCrystalline_5325d36d0d7c123f
import Definitions.hex_98.hex_bb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__HeckeLAdicCharacterDeRham_3b9264f2cb74b969
import Definitions.hex_9b.hex_10.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ConclusionAbsPow_62651d105448ad37
import Definitions.hex_f4.hex_06.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoldsFinite_b44be22535f24c65
import Definitions.hex_f0.hex_85.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsSteinberg_c89f3f0c88ae6baa
import Definitions.hex_18.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WdParameterMonodromyZeroIffPotentiallyCrystallin
import Definitions.hex_0e.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLocalPrimeAinf
import Definitions.hex_84.hex_75.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__MetAndHolds_3f1fd4d8e9941b7a
import Theorems.hex_68.hex_ac.Thm_GlobalTheory_Published_CharCrysModel_isUnram_iff
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_8b.hex_b8.Thm_GlobalTheory_LocLanglands_Test_unr_lpOfChar_iff
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_63.hex_ed.Thm_GlobalTheory_PstLaws_unr_wdAt_iff
import Theorems.hex_a5.hex_41.Thm_GlobalTheory_Published_CharWDModel_holds_finite
import Theorems.hex_a1.hex_a6.Thm_GlobalTheory_Published_ParamAboveModel_isComp_loc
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
theorem _root_.solution (P : LocPrime l) (ι : Qbar l ≃+* ℂ)
    {O : Type} [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O]
    {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)}
    (Bw : LocBridge l E Ω (Dec (F := E) A) O) (h : IsPlaceOver A w) (hj : GlobalTheory.Pst.Induces Bw)
    {art : Ideles E →* Gab E Ω} (ha : IsGlobalArtin art) {χ : HChar E} {k : ℕ} (hk : 0 < k)
    (hχ : χ.OrderDvd k) {μ : G E Ω →* (Qbar l)ˣ} (hμ : Continuous μ) (hL : IsLAdicOf art ι χ 0 μ)
    (hr : IsPstAt P Bw ((rk1 μ).comp (Dec (F := E) A).subtype))
    {a : Weil h →* (w.adicCompletion E)ˣ} (ha' : IsLocalArtin h a) :
    IsCrysAt P Bw ((rk1 μ).comp (Dec (F := E) A).subtype) ↔ χ.UnrAt w := by
  have hξ := ParamAboveModel.isComp_loc (w := w) χ
  rw [← GlobalTheory.PstLaws.unr_wdAt_iff Bw h hj P ι _ hr, CharWDModel.holds_finite P ι Bw h hj ha hk hχ hμ hL hr hξ ha',
    GlobalTheory.LocLanglands.Test.unr_lpOfChar_iff ha' hξ.1]
  exact isUnram_iff χ w
end GlobalTheory.Published.CharCrysModel
