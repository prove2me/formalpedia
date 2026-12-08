-- Prove2me | solution 1 for PositivityTheory.Rg.Rs.StrStepC.sat_expand
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-08T06:40:27.906875+00:00
-- url     : https://prove2.me/submissions/7cc74201-7ae6-4cfb-aaf0-ec869143940d

import Definitions.hex_3b.hex_ab.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PStringStepB
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_1a.hex_ed.Def_GroundTheory_PAdicHodge_AInfGalois
import Definitions.hex_2d.hex_c7.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PStringStepC
import Theorems.hex_61.hex_85.Thm_PositivityTheory_Rg_Rs_StrStepC_satTw_string
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DiscSpec
open scoped ComplexConjugate
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.StrStepC
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
namespace PositivityTheory.Rg.Rs.StrStepC
theorem _root_.solution (hI : SatInd2) (hA : SatAsc) (hH : SatHerm) {r s : ℕ} (V : Submodule ℂ (Sm E (r + s)))
    (V₁ : Submodule ℂ (Sm E r)) (V₂ : Submodule ℂ (Sm E s)) (z₁ z₂ : ℂ) (hV : IsDiscrete V) (hV₁ : IsDiscrete V₁)
    (hV₂ : IsDiscrete V₂) (hemb : Emb V (MemInd2 (tw V₁ z₁) (tw V₂ z₂))) {a₁ d₁ a₂ d₂ : ℕ} (π₁ : CuspSub E a₁)
    (π₂ : CuspSub E a₂) (ha₁ : 1 ≤ a₁) (ha₂ : 1 ≤ a₂) (hu₁ : π₁.IsUnitary) (hn₁ : IsNormalised π₁)
    (hu₂ : π₂.IsUnitary) (hn₂ : IsNormalised π₂) (h₁ : AscEmb V₁ π₁ d₁) (h₂ : AscEmb V₂ π₂ d₂) :
    ∀ᶠ w : HeightOneSpectrum (𝓞 E) in Filter.cofinite, ∃ BV B₁ B₂ : Multiset ℂˣ, SatV V w BV ∧
      (CG.mk π₁).HasSat w B₁ ∧ (CG.mk π₂).HasSat w B₂ ∧
      BV.map (fun b : ℂˣ => (b : ℂ)) =
        (∑ i : Fin d₁, B₁.map fun b : ℂˣ =>
          (b : ℂ) * ((Ideal.absNorm w.asIdeal : ℕ) : ℂ) ^ (-(z₁ - (s : ℂ) / 2 + (spehExp d₁ i : ℂ)))) +
          ∑ j : Fin d₂, B₂.map (fun b : ℂˣ =>
            (b : ℂ) * ((Ideal.absNorm w.asIdeal : ℕ) : ℂ) ^ (-(z₂ + (r : ℂ) / 2 + (spehExp d₂ j : ℂ)))) ∧
      BV.map (fun b => (star b)⁻¹) = BV ∧ B₁.map (fun b => (star b)⁻¹) = B₁ ∧ B₂.map (fun b => (star b)⁻¹) = B₂ := by
  filter_upwards [hI E r s V V₁ V₂ z₁ z₂ hV hV₁ hV₂ hemb, hA E r a₁ d₁ V₁ π₁ hV₁ h₁,
    hA E s a₂ d₂ V₂ π₂ hV₂ h₂] with w hw hw₁ hw₂
  obtain ⟨B, C₁, C₂, hB, hC₁, hC₂, e⟩ := hw
  obtain ⟨B₁, hs₁, hall₁⟩ := hw₁
  obtain ⟨B₂, hs₂, hall₂⟩ := hw₂
  refine ⟨B, B₁, B₂, hB, hs₁, hs₂, ?_, (hH E (r + s) w B).1 V hV hB, (hH E a₁ w B₁).2 π₁ ha₁ hu₁ hn₁ hs₁,
    (hH E a₂ w B₂).2 π₂ ha₂ hu₂ hn₂ hs₂⟩
  rw [e, satTw_string w _ C₁ B₁ (spehExp d₁) (hall₁ C₁ hC₁), satTw_string w _ C₂ B₂ (spehExp d₂) (hall₂ C₂ hC₂)]
end PositivityTheory.Rg.Rs.StrStepC
