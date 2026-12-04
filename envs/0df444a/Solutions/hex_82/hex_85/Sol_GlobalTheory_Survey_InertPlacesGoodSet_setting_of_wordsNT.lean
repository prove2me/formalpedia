-- Prove2me | solution 1 for GlobalTheory.Survey.InertPlacesGoodSet.setting_of_wordsNT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:31:40.229281+00:00
-- url     : https://prove2.me/submissions/7180d104-1688-4b10-8a24-6a91b566b6be

import Mathlib
import Definitions.hex_27.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_CommutingEndomorphismCondition
import Definitions.hex_19.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_CrystallineLatticeOfJumpPoints
import Definitions.hex_f1.hex_81.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachCoordinates
import Definitions.hex_1c.hex_49.Def_Formalism_SharpRestriction_LevelLetterCocycles_RamifiedCoefficientChains
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_d2.hex_0c.Def_Development_AbelianVarietyTheory_Counterexamples_HeckeCharacterExamples_InertPlacesGoodSet
import Theorems.hex_e8.hex_e4.Thm_Formalism_MainNotions_N_caseA_of_unram
import Theorems.hex_02.hex_aa.Thm_Formalism_MainNotions_N_nLet_neZero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Survey GlobalTheory.Survey.InertPlacesGoodSet
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions Formalism.MainNotions.N Module
variable {D : D7} {L : SizeData₂ D} {HW : HWOf D.loc} {i : D.nd.Loc}
    {r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i))}
    {ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))} {π : D.nd.X i}
    {w : HeightOneSpectrum (𝓞 D.host.E)} {hw : w ∈ placesOver D.host.E (D.nd.l i)}
    {Cx : TruncatedSeriesCountingIdentities.CoefExt D i w hw} {hG : Good (D.nbr i w hw).Kw 1 Cx.LL}
attribute [local instance] nLet_neZero
namespace GlobalTheory.Survey.InertPlacesGoodSet
theorem _root_.solution (h2l : D.nd.l i ≠ 2) {Wd : WordDat (nLet i w hw)}
    (hb : WordBase L HW i r ρ π w hw Cx hG Wd) (hN : WordsNT Wd)
    (ft : Fintype (↥(D.nbr i w hw).Kw.1 →ₐ[ℚ_[D.nd.l i]] ↥Cx.LL.1))
    (T₁ T₂ : LatW i w hw Cx) (F : LatHom T₁.L T₂.L) (h2 : IsTwistedDualOfGaloisRep i ρ π w hw Cx T₂) (h1 : IsSubOfTwistedDualSums i r w hw Cx T₁)
    (hF : F.Onto) :
    TruncatedSeriesCountingBounds.HidaSetting ((D.loc (D.nd.l i)).PD (D.nbr i w hw).Kw) (WW HW i w hw Cx hG) T₁ T₂ F
      Wd.b Wd.w Wd.S Wd.η Wd.m Wd.up Wd.sz Wd.Mi Wd.hi :=
  ⟨caseA_of_unram (D.loc (D.nd.l i)) (HW (D.nd.l i)) hG hb.unram h2l,
    ⟨(hb.t1 T₁ h1).1, (hb.t2 T₂ h2).1, hF⟩, hN.eta_lt, (hb.t1 T₁ h1).2.1, (hb.t2 T₂ h2).2 ft,
    fun a ha => (hb.thick_or a).resolve_left ha, (hb.t1 T₁ h1).2.2⟩
end GlobalTheory.Survey.InertPlacesGoodSet
