-- Prove2me | solution 1 for GlobalTheory.Pst.BridgeParam.wdPst_enlarge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T08:01:13.477791+00:00
-- url     : https://prove2.me/submissions/3c3bbfbf-3a0a-46e5-bffa-8bf4694ced29

import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_e0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalFilDR
import Definitions.hex_40.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalIndepBridge
import Definitions.hex_20.hex_21.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CharpolyWeilDelignePotSemistableEnlargeCoefficie
import Definitions.hex_d0.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsPotentiallySemistableCoefficientFieldEnlarge
import Definitions.hex_3a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeilDeligneParamAboveLIndependentLocalEmbedding
import Theorems.hex_db.hex_1d.Thm_GlobalTheory_Pst_BridgeParam_wdPst_eq_of_map
import Theorems.hex_1e.hex_aa.Thm_GlobalTheory_Pst_BridgeParam_mem_span_dQ
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_41.hex_87.Thm_GlobalTheory_InfAdeleCM_exists_decomp
import Theorems.hex_60.hex_19.Thm_GlobalTheory_PstExt_isPst_enlarge
import Theorems.hex_1f.hex_3c.Thm_GlobalTheory_Pst_EnlargeCoeff_dQ_mulD
import Theorems.hex_82.hex_89.Thm_GlobalTheory_Pst_EnlargeCoeff_dQ_weilD
import Theorems.hex_bb.hex_48.Thm_GlobalTheory_Pst_EnlargeCoeff_exists_decomp
import Theorems.hex_d4.hex_04.Thm_GlobalTheory_Pst_EnlargeCoeff_incV_mulVec
import Theorems.hex_ea.hex_ea.Thm_GlobalTheory_Pst_EnlargeCoeff_incV_smul
import Theorems.hex_fb.hex_31.Thm_GlobalTheory_Pst_EnlargeCoeff_tensQ_onB
import Theorems.hex_c1.hex_f8.Thm_GlobalTheory_Pst_EnlargeCoeff_tensQ_smul
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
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
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial GlobalTheory.Pst
open GlobalTheory.WeilDeligne TensorProduct Module Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory GlobalTheory.Pst GlobalTheory.Pst.BridgeParam
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l) (ι : Om l ≃+* ℂ)
  {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)}
  {O O' : Type} [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O]
  [CommRing O'] [Algebra ℤ_[l] O'] [TopologicalSpace O']
  (B : LocBridge l E Ω (Dec (F := E) A) O) (B' : LocBridge l E Ω (Dec (F := E) A) O')
  (h : IsPlaceOver A w) (hj : Induces B) (hj' : Induces B')
open EnlargeCoeff
namespace GlobalTheory.Pst.BridgeParam
theorem _root_.solution {m : ℕ} {L₁ L₂ : FinExt l} (hL : L₁.1 ≤ L₂.1) (r₁ : ↥(Dec (F := E) A) →* GL (Fin m) ↥L₁.1)
    (hV₁ : IsPst P (B.repE L₁ r₁)) :
    wdPst P ι B h hj (B.repE L₁ r₁) =
      wdPst P ι B h hj (B.repE L₂ (mapRep (IntermediateField.inclusion hL).toRingHom r₁)) := by
  have hV₂ := GlobalTheory.PstExt.isPst_enlarge P B hL r₁ hV₁
  haveI := hV₁.finite
  haveI := hV₂.finite
  obtain ⟨n, b, π, hπ, hsum⟩ := exists_decomp hL (m := m)
  have hf : ∀ g v, incV hL m (B.repE L₁ r₁ g v) =
      B.repE L₂ (mapRep (IntermediateField.inclusion hL).toRingHom r₁) g (incV hL m v) :=
    fun g v => incV_mulVec hL _ v
  have hπ' : ∀ (j : Fin n) (g : ↥(GK B.Kw)) (v : Fin m → ↥L₂.1),
      π j (B.repE L₂ (mapRep (IntermediateField.inclusion hL).toRingHom r₁) g v) = B.repE L₁ r₁ g (π j v) :=
    fun j g v => hπ j (r₁ (B.e.symm g) : Matrix (Fin m) (Fin m) ↥L₁.1) v
  generalize B.repE L₂ (mapRep (IntermediateField.inclusion hL).toRingHom r₁) = ρ₂ at *
  generalize B.repE L₁ r₁ = ρ₁ at *
  refine wdPst_eq_of_map P ι B B h hj hj hV₁ hV₂ ((Module.finrank_fin_fun _).trans (Module.finrank_fin_fun _).symm)
    (IntermediateField.inclusion hL).toRingHom (fun _ => rfl) (dQ P hf)
    (fun a x => Subtype.ext (tensQ_smul P _ (incV_smul hL) a x.1)) (dQ_mulD P hf) (dQ_weilD P B h hf) 1 one_ne_zero
    (fun x => ?_) fun x => ?_
  · have e1 : dQ P hf (monD P ρ₁ x) = monD P ρ₂ (dQ P hf x) := Subtype.ext (tensQ_onB P _ _ x.1)
    exact e1.trans (Subtype.ext (one_smul ↥L₂.1 (monD P ρ₂ (dQ P hf x)).1).symm)
  · exact mem_span_dQ P ι hf b π hπ' hsum x
end GlobalTheory.Pst.BridgeParam
