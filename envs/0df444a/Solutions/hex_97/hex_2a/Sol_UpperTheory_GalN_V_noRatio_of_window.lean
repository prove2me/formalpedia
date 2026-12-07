-- Prove2me | solution 1 for UpperTheory.GalN.V.noRatio_of_window
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:03:16.261613+00:00
-- url     : https://prove2.me/submissions/a782b8b6-900f-4f21-9331-f2e4cdb961f8

import Definitions.hex_5a.hex_12.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AdmissibleResidues_SphericalOfHasSat
import Definitions.hex_b4.hex_1e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AdmissibleResidues_MonodromyFreeOfNoRatio
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_ad.hex_16.Thm_GlobalTheory_IndefiniteRowSideFullHecke_BlockSumMultiplicities_SecondTwistCrystallineSmall_le
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_54.hex_8e.Thm_GlobalTheory_LocalInv_one_lt_normV
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N Polynomial Module
open GlobalTheory GlobalTheory.WeilDeligne
open UpperTheory UpperTheory.GalN UpperTheory.GalN.V
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
namespace UpperTheory.GalN.V
theorem _root_.solution {x : WD h} {g : ↥(Weil h)} (hg : deg g = 1) {c : ℝ}
    (hx : ∀ α ∈ x.eig g, c < ‖α‖ ∧ ‖α‖ < ((normV w : ℕ) : ℝ) * c) : NoRatio x g := by
  intro α hα hβ
  have h1 := (hx α hα).1
  have h2 := (hx _ hβ).2
  rw [hg, zpow_one, norm_mul, Complex.norm_natCast] at h2
  have hq : (0 : ℝ) < ((normV w : ℕ) : ℝ) := by exact_mod_cast zero_lt_one.trans (GlobalTheory.WeilDeligne.one_lt_normV w)
  exact absurd (lt_of_mul_lt_mul_left h2 hq.le) (not_lt.2 h1.le)
end UpperTheory.GalN.V
