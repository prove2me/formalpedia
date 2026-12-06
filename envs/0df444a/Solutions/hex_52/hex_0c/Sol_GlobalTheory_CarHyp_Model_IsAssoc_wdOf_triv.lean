-- Prove2me | solution 1 for GlobalTheory.CarHyp.Model.IsAssoc.wdOf_triv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T20:45:36.707738+00:00
-- url     : https://prove2.me/submissions/c3284679-206a-45f3-b061-b5bc0d144065

import Mathlib
import Definitions.hex_2c.hex_db.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__CaraianiAboveLHyp_dc34e24a8da0dec5
import Definitions.hex_79.hex_2d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__DualIsConjOfIsCsd_cc7e0bf2c57fe70a
import Definitions.hex_e8.hex_54.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SemisimpleConjOfTraceEqual
import Definitions.hex_8d.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeilTraceEqOfSameWd
import Definitions.hex_61.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FontaineParameterInvariantUnderConjugation
import Definitions.hex_6e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeilDeligneParamMonodromyEqZeroIff
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_a8.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__IsLocCompTrivIff_a0637ddb46c00027
import Theorems.hex_dc.hex_b5.Thm_GlobalTheory_CarHyp_Model_isLocComp_triv_iff
import Theorems.hex_e2.hex_05.Thm_GlobalTheory_CarHyp_Model_triv_contra
import Theorems.hex_2f.hex_3f.Thm_GlobalTheory_CarHyp_Model_rec_triv
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_63.hex_3a.Thm_GlobalTheory_LocGlobAll_Model_rec_triv
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.CarHyp GlobalTheory.CarHyp.Model
open GlobalTheory.TheRec
variable {E : Type} (Ω : Type) [Field E] [NumberField E] [IsCMField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {l : ℕ} [Fact l.Prime] (ι : Qbar l ≃+* ℂ) {a : ℕ}
namespace GlobalTheory.CarHyp.Model
namespace IsAssoc
theorem _root_.solution {R : G E Ω →* GL (Fin 1) (Qbar l)} (H : IsAssoc (CuspSub.triv E (le_refl 1)) ι R)
    {w : HeightOneSpectrum (𝓞 E)} (hl : ((l : ℕ) : 𝓞 E) ∉ w.asIdeal) {A : ValuationSubring Ω} (h : IsPlaceOver A w)
    {rc} (hrc : IsTheRec h rc) : wdOf h hl ι R = WD.mk (WDRep.diag h fun _ : Fin 1 => 1) := by
  have h2 : (CuspSub.triv E (le_refl 1)).IsLocComp w (SmIrr.triv _) := (isLocComp_triv_iff _).2 fun _ _ => rfl
  rw [H.unr w hl A h rc hrc _ _ h2 ?_ (triv_contra _), rec_triv Ω hrc.1 h2]
  exact (Submodule.ne_bot_iff _).2 ⟨(1 : ℂ), fun x => (one_smul ℂ _).symm, fun e => one_ne_zero (α := ℂ) e⟩
end IsAssoc
end GlobalTheory.CarHyp.Model
