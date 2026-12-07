-- Prove2me | solution 1 for GlobalTheory.TwistPdeltaPlaces.exists_nat_sub_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:57:56.5324+00:00
-- url     : https://prove2.me/submissions/bd6adf6e-9f01-4566-8b84-f59ec05aacbc

import Mathlib
import Definitions.hex_e7.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsIsScalar
import Definitions.hex_f7.hex_6c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsIsClassSystem
import Definitions.hex_ba.hex_31.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChangeOfSplittingPair
import Definitions.hex_bb.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__WeilRepresentationUnitaryPair_ea616377c41c0a47
import Definitions.hex_a4.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UniversalAnticyclotomicCharacterLaws
import Definitions.hex_41.hex_8f.Def_Formalism_LocalToGlobal_IndefiniteReal_ZeroPartEigenvalueConvention
import Definitions.hex_75.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjugatePlacesDistinct
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_2a.hex_a7.Thm_Formalism_IndefR_FWT_KapIs_eq
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_32.hex_b3.Thm_GlobalTheory_FinWeil_IsHeis_ne_zero
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_6e.hex_d5.Thm_GlobalTheory_SeriesTie_HeckeTie_eq
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum IsDedekindDomain NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.ExportSeries GlobalTheory.SeriesTie
open Formalism.IndefR.Links
open Neutral.B1 (Ideles)
open GlobalTheory.HeckeGal (Gab toAb IsGlobalArtin)
open Formalism.L2.Host (embLL0)
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.TwistPdeltaPlaces
namespace GlobalTheory.TwistPdeltaPlaces
theorem _root_.solution {E : Type} [Field E] [NumberField E] (P : IsDedekindDomain.HeightOneSpectrum (𝓞 E))
    {q : ℕ} (hq : q.Prime) (hc : Nat.card (𝓞 E ⧸ P.asIdeal) = q) (x : 𝓞 E) :
    ∃ n : ℕ, x - (n : 𝓞 E) ∈ P.asIdeal := by
  haveI : Finite (𝓞 E ⧸ P.asIdeal) := Nat.finite_of_card_ne_zero (by rw [hc]; exact hq.ne_zero)
  letI : Fintype (𝓞 E ⧸ P.asIdeal) := Fintype.ofFinite _
  let e : ZMod q ≃+* (𝓞 E ⧸ P.asIdeal) :=
    ZMod.ringEquivOfPrime _ hq (Nat.card_eq_fintype_card.symm.trans hc)
  refine ⟨(e.symm (Ideal.Quotient.mk _ x)).val, ?_⟩
  rw [← Ideal.Quotient.eq, map_natCast]
  have h1 : ((e.symm (Ideal.Quotient.mk P.asIdeal x)).val : ZMod q) = e.symm (Ideal.Quotient.mk _ x) := by
    haveI : Fact q.Prime := ⟨hq⟩
    exact ZMod.natCast_zmod_val _
  have h2 : e (((e.symm (Ideal.Quotient.mk P.asIdeal x)).val : ℕ) : ZMod q) =
      ((e.symm (Ideal.Quotient.mk P.asIdeal x)).val : 𝓞 E ⧸ P.asIdeal) := map_natCast e _
  rw [← h2, h1, RingEquiv.apply_symm_apply]
end GlobalTheory.TwistPdeltaPlaces
