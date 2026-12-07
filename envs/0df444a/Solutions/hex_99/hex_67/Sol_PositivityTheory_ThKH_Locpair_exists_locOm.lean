-- Prove2me | solution 1 for PositivityTheory.ThKH.Locpair.exists_locOm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:44:02.115649+00:00
-- url     : https://prove2.me/submissions/b422ba76-d202-46bf-a5b3-bc9f9c72944d

import Definitions.hex_5b.hex_79.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_LocpairAlg
import Definitions.hex_ec.hex_d0.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfDictAd
import Definitions.hex_1a.hex_2e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_GlobalUnitScalingHaarProductFormula
import Definitions.hex_2b.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_BoxFunMemSB
import Definitions.hex_fb.hex_aa.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_LocpairRep
import Theorems.hex_93.hex_c1.Thm_PositivityTheory_ThKH_Locpair_exists_ext
import Theorems.hex_d8.hex_c1.Thm_PositivityTheory_ThKH_Locpair_std_ne
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_ee.hex_b2.Thm_Formalism_IndefR_FWT_exists_ext
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_2f.hex_e0.Thm_Formalism_L2_NT_IsTeich_map_zero
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_49.hex_97.Thm_GlobalTheory_EmbChart_atPlace_mul_right
import Theorems.hex_ca.hex_73.Thm_GlobalTheory_EmbChart_compFin_tensAt
import Theorems.hex_fc.hex_50.Thm_GlobalTheory_EmbChart_evFin_atPlace
import Theorems.hex_ed.hex_2d.Thm_GlobalTheory_EmbChart_tensAt_mul_right
import Theorems.hex_fe.hex_ce.Thm_GlobalTheory_EmbChart_tensAt_tmul
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_64.hex_73.Thm_GlobalTheory_InfTypeLocal_exists_ext
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_aa.hex_06.Thm_GlobalTheory_StdFrames_exists_base
import Theorems.hex_8d.hex_09.Thm_PI_VolStabS_IsAdmS_adm
import Theorems.hex_e8.hex_66.Thm_PositivityTheory_ThKH_Locpair_in_locW
import Theorems.hex_ae.hex_17.Thm_PositivityTheory_ThKH_Locrep_acts_res
import Theorems.hex_e3.hex_aa.Thm_PositivityTheory_ThKH_Locrep_eq_of_acts
import Theorems.hex_97.hex_1e.Thm_PositivityTheory_ThKH_Locrep_exists_base
import Theorems.hex_10.hex_7c.Thm_PositivityTheory_ThKH_Locrep_res_mem
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKH PositivityTheory.ThKH.Locpair
open scoped Matrix TensorProduct GlobalTheory.VacAny
open NumberField IsDedekindDomain GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes PositivityTheory.ThK PositivityTheory.ThKH.Locrep
open MeasureTheory
open GlobalTheory.EmbChart (atPlace evFin_atPlace atPlace_mul_right tensAt tensAt_tmul compFin_tensAt tensAt_mul_right)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {v : Pl F}
variable {κ : Type} [Fintype κ] {ψ : AddChar (AF F) ℂ}
namespace PositivityTheory.ThKH.Locpair
theorem _root_.solution (hψ : IsStd ψ) {G : Type} [Monoid G] (om : G →* Module.End ℂ ((κ → AF F) → ℂ))
    (hp : ∀ g, ∀ Φ ∈ schA F κ, om g Φ ∈ schA F κ)
    (ha : ∀ g, ∀ l ∈ (adeleClass F).adm κ, l ∘ₗ om g ∈ (adeleClass F).adm κ)
    (hc : ∀ g, ∀ w : (κ → AF F) × (κ → AF F), atPlace v (1 : Fv F v) • w = 0 →
      ∀ Φ ∈ schA F κ, om g (schr ψ w Φ) = schr ψ w (om g Φ)) : ∃ omv, IsLocOm v om omv := by
  obtain ⟨r₀, x₀, h₀, h₁⟩ := exists_base κ v
  let T : G → Module.End ℂ ((κ → Fv F v) → ℂ) := fun g => res v x₀ ∘ₗ om g ∘ₗ tensL v r₀
  have hT : ∀ g φ, T g φ = res v x₀ (om g (tens (evFin F v) φ r₀)) := fun _ _ => rfl
  have pres : ∀ g, ∀ φ ∈ SB _, T g φ ∈ SB _ := fun g φ hφ => res_mem v x₀ (hp g _ (h₀ φ hφ).2)
  have acts : ∀ g, ∀ φ ∈ SB _, Acts (evFin F v) (om g) φ (T g φ) := fun g φ hφ =>
    acts_res v hψ.1 (std_ne hψ v) hψ.2.1 (hp g) (ha g) (fun w h1 h2 => hc g w (by
      rw [← in_locW, locW, h1, h2, map_zero]; rfl)) h₁ hφ (h₀ φ hφ)
  obtain ⟨ρ, hρ⟩ := exists_ext (SB _) T pres
    (fun φ hφ => (eq_of_acts v h₁ (h₀ φ hφ) (T := om 1) fun r _ => by rw [map_one]; rfl).symm)
    (fun g g' φ hφ => by rw [hT, hT g, ← acts g' φ hφ r₀ (h₀ φ hφ), map_mul]; rfl)
  exact ⟨ρ, fun g φ hφ => by rw [hρ g φ hφ]; exact ⟨pres g φ hφ, acts g φ hφ⟩⟩
end PositivityTheory.ThKH.Locpair
