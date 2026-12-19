-- Prove2me | solution 1 for UpperTheory.V.Af.StrongMultiplicityOne.smoCentral_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-19T00:43:34.541734+00:00
-- url     : https://prove2.me/submissions/663ab1da-6893-4798-af91-a69b61aed546

import Mathlib
import Definitions.hex_fb.hex_23.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_StrongMultiplicityOne_Imports
import Definitions.hex_67.hex_88.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsUnitaryOfCharIff
import Definitions.hex_f9.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SatakeParametersOfTwist
import Definitions.hex_01.hex_72.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_StrongMultiplicityOne_StrongMultOneC
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.FourierWhittaker (whittaker)
open GlobalTheory.CuspRep (GA Af Ad ratGL finGL locGL pFin pLoc sFin sLoc)
open UpperTheory.V.Af.Smo hiding psiR conv Cen SameSat ArchStep LinChange ArchKir PsiInf EmbY FinKir ChartCont ConvCont ConvFub ConvNice SeedConv EigMap KillP SphAll Vanish OrthStep OrthConv EigOfSat Seed SetUp Pair CenSame
open GlobalTheory.CuspRep (Cinf Lie chart infGL pInf sInf toL lmul invSet)
open scoped SchwartzMap FourierTransform RealInnerProductSpace ContDiff Topology
open UpperTheory UpperTheory.V UpperTheory.V.Af UpperTheory.V.Af.StrongMultiplicityOne
namespace UpperTheory.V.Af.StrongMultiplicityOne
theorem _root_.solution (h2 : CenSame) (h3 : Pair) (h4 : Compl) (h4' : Proj) (h5 : OrthTr) (h6 : OrthConv) : SmoCentral := by
  intro E _ _ _ n hn U U' sU sU' iU iU' l hs
  have l' := h2 E n U U' iU.1 hs l
  have si : Fb.Stab (U ⊓ U') :=
    ⟨fun X φ h => ⟨sU.ρ X φ h.1, sU'.ρ X φ h.2⟩, fun X φ h => ⟨sU.σ X φ h.1, sU'.σ X φ h.2⟩,
      fun X φ h => ⟨sU.τ X φ h.1, sU'.τ X φ h.2⟩⟩
  rcases iU'.2 _ inf_le_right si with h0 | h0
  · exfalso
    let μ : Measure (Reduction.normOneGL E n) := Measure.haar
    obtain ⟨C, sC, hsup, ho⟩ := h4 E n μ U l sU
    obtain ⟨D, hD, hD0, sD, hs'⟩ := h4' E n U U' C sU sU' sC h0 iU'.1 (l'.trans hsup.ge) hs
    have lD : D ≤ centralCuspForms E n := hD.trans (le_sup_right.trans hsup.le)
    obtain ⟨φ, hφ, φ', hφ', β, β', e, h⟩ := h3 E n hn U D iU.1 hD0 l lD sU sD hs'
    exact h (h6 E n μ φ φ' (l hφ) (lD hφ')
      (h5 E n μ U D l lD sU sD (fun a ha b hb => ho a ha b (hD hb)) φ hφ φ' hφ') β β' e)
  · exact ((iU.2 U' (inf_eq_right.1 h0) sU').resolve_left iU'.1).symm
end UpperTheory.V.Af.StrongMultiplicityOne
