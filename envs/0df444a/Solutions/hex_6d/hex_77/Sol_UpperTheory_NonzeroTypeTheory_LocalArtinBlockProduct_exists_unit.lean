-- Prove2me | solution 1 for UpperTheory.NonzeroTypeTheory.LocalArtinBlockProduct.exists_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T10:12:40.374141+00:00
-- url     : https://prove2.me/submissions/f39fe163-0c18-406d-a041-2c5ed11c9819

import Definitions.hex_45.hex_73.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_FiniteDimensionalTranslationCoordinates
import Definitions.hex_93.hex_54.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_LocalArtinBlockProduct
import Theorems.hex_a3.hex_2e.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_mp
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_f2.hex_31.Thm_Formalism_HC_D7_ord_eq
import Theorems.hex_be.hex_eb.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_ord_eq
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_f4.hex_57.Thm_GlobalTheory_LocGL_valuation_eq_one_iff
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_29.hex_eb.Thm_GlobalTheory_OneBasis_valuation_eq_one_iff
import Theorems.hex_1f.hex_d8.Thm_GlobalTheory_SmGL_ord_eq_zero_iff
import Theorems.hex_35.hex_23.Thm_GlobalTheory_WeilDeligne_deg_ineIncl
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.WeilDeligne.deg_ineIncl



set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Polynomial
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp GlobalTheory.UnitaryBC UpperTheory.V.Af
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Matrix UpperTheory.TNZ
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open UpperTheory UpperTheory.NonzeroTypeTheory
open UpperTheory.NonzeroTypeTheory.LocalArtinBlockProduct
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
  {a : Weil h →* (w.adicCompletion E)ˣ}
namespace UpperTheory.NonzeroTypeTheory.LocalArtinBlockProduct
theorem _root_.solution (ha : IsLocalArtin h a) (t : Ine (F := E) A) :
    ∃ u, unitIncl (w.adicCompletion E) u = a (ineIncl h t) := by
  have h0 := ha.ord_eq (ineIncl h t)
  rw [deg_ineIncl, neg_zero] at h0
  exact valuation_eq_one_iff.mp (ord_eq_zero_iff.mp h0)
end UpperTheory.NonzeroTypeTheory.LocalArtinBlockProduct
