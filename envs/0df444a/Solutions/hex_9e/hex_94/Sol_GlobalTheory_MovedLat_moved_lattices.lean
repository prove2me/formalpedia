-- Prove2me | solution 1 for GlobalTheory.MovedLat.moved_lattices
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T11:11:20.990739+00:00
-- url     : https://prove2.me/submissions/3727d514-b4ca-492f-a153-13cd5b91550e

import Mathlib
import Definitions.hex_56.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PerCEmb
import Definitions.hex_66.hex_46.Def_Formalism_LocalToGlobal_IndefiniteReal_ThPinsR
import Definitions.hex_48.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemLatOIffExistsActO
import Definitions.hex_ca.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SplitOffBadOfSuppSplitOff
import Definitions.hex_85.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSelfDualCHLat
import Theorems.hex_af.hex_d4.Thm_GlobalTheory_MovedLat_hLat_one
import Theorems.hex_c6.hex_60.Thm_GlobalTheory_MovedLat_isSelfDualC_hLat
import Theorems.hex_ff.hex_fb.Thm_GlobalTheory_MovedLat_actO_mem
import Theorems.hex_3b.hex_f1.Thm_GlobalTheory_MovedLat_fwd
import Theorems.hex_18.hex_1f.Thm_GlobalTheory_MovedLat_bwd
import Theorems.hex_ad.hex_96.Thm_GlobalTheory_MovedLat_latG_eq
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_14.hex_21.Thm_GlobalTheory_AdelicLatMove_actO_actO_inv
import Theorems.hex_1d.hex_36.Thm_GlobalTheory_Member_coe_selfDualLatticeInFrameCoordinates_eq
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
open NumberField Matrix Complex MeasureTheory IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.AdTh
open GlobalTheory.SW hiding Level IsSB
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum
open scoped TensorProduct Classical ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open GlobalTheory GlobalTheory.MovedLat
open GlobalTheory.AdelicLatMove GlobalTheory.AdLat Formalism.IndefR
variable {D : D7}
namespace GlobalTheory.MovedLat
theorem _root_.solution : ∀ (D : D7) (V W : HSp D) (ΛV : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E)) (ΛW : Submodule (𝓞 D.host.E) (Fin W.rank → D.host.E)), (ΛV : Set (Fin V.rank → D.host.E)) = L0c D V → (ΛW : Set (Fin W.rank → D.host.E)) = L0c D W → IsSelfDualC V ΛV → IsSelfDualC W ΛW → ∀ (h : GA D V) (k : GA D W), IsSelfDualC V (Formalism.IndefR.Bridge.hLat V (Formalism.IndefR.FWT.fin V h)) ∧ IsSelfDualC W (Formalism.IndefR.Bridge.hLat W (Formalism.IndefR.FWT.fin W k)) ∧ (∀ u : WO V W, u ∈ (latO V W (Formalism.IndefR.Bridge.hLat V (Formalism.IndefR.FWT.fin V h) : Set (Fin V.rank → D.host.E)) (Formalism.IndefR.Bridge.hLat W (Formalism.IndefR.FWT.fin W k) : Set (Fin W.rank → D.host.E)) fun _ => True) ↔ ∃ u₀ ∈ (latO V W (ΛV : Set (Fin V.rank → D.host.E)) (ΛW : Set (Fin W.rank → D.host.E)) fun _ => True), u = actO V W h k u₀) ∧ Formalism.L2.Pj.latG W k = Submodule.span (𝓞 D.host.E) {w | ∃ a : D.host.E, a ∈ D.host.AA ∧ ∃ v ∈ Formalism.IndefR.Bridge.hLat W (Formalism.IndefR.FWT.fin W k), w = a • v} ∧ Formalism.IndefR.Bridge.hLat V 1 = ΛV ∧ Formalism.IndefR.Bridge.hLat W 1 = ΛW := by
  intro D V W ΛV ΛW hV hW _ _ h k
  obtain rfl : ΛV = GlobalTheory.Member.latC V := SetLike.coe_injective (hV.trans (GlobalTheory.Member.coe_selfDualLatticeInFrameCoordinates_eq V).symm)
  obtain rfl : ΛW = GlobalTheory.Member.latC W := SetLike.coe_injective (hW.trans (GlobalTheory.Member.coe_selfDualLatticeInFrameCoordinates_eq W).symm)
  refine ⟨isSelfDualC_hLat V _, isSelfDualC_hLat W _, fun u => ⟨fun hu => ?_, ?_⟩, latG_eq W k, hLat_one V, hLat_one W⟩
  · exact ⟨_, actO_mem V W h⁻¹ k⁻¹ _ _ _ _ (bwd V h) (bwd W k) u hu, (actO_actO_inv V W h k u).symm⟩
  · rintro ⟨u₀, hu, rfl⟩
    exact actO_mem V W h k _ _ _ _ (fwd V h) (fwd W k) u₀ hu
end GlobalTheory.MovedLat
