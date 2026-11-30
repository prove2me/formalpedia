-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.TwMulPf.transp_isTensor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:57:31.657288+00:00
-- url     : https://prove2.me/submissions/42c09e27-1467-41e4-b4bd-59e44e65aa2a

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_6a.hex_dd.Def_Development_EtaleCohomology_TateTwists_EtaleTateTwistSingletonTensorGenMul
import Definitions.hex_9d.hex_9b.Def_Development_EtaleCohomology_TateTwists_EtaleTateTwistTensorIsoOfGeneratorMapIso
import Theorems.hex_2b.hex_91.Thm_LateralTheory_EtaleFoundations_TwMulPf_sec_map_id
import Theorems.hex_8a.hex_c4.Thm_LateralTheory_EtaleFoundations_TwMulPf_loc_mono
import Theorems.hex_13.hex_e8.Thm_LateralTheory_EtaleFoundations_TwMulPf_transp_lift

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
noncomputable section
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.TwMulPf
variable {R : Type} [CommRing R]
namespace LateralTheory.EtaleFoundations.TwMulPf
theorem _root_.solution {I J K K' : Cx R} (μ : Pair I J K) (ψ : K ≅ K') (hμ : μ.IsTensor) :
    (transp μ ψ).IsTensor := by
  refine ⟨fun U w y => ?_, fun U w x hx => ?_⟩
  · refine loc_mono (hμ.1 U w (Sec.map (ψ.inv.f w) y)) fun V g ⟨x, hx⟩ => ⟨x, ?_⟩
    rw [transp_lift, hx, ← sec_res_map, sec_map_comp, ← HomologicalComplex.comp_f, ψ.inv_hom_id,
      HomologicalComplex.id_f, sec_map_id]
  · refine hμ.2 U w x ?_
    rw [transp_lift] at hx
    have := congrArg (Sec.map (ψ.inv.f w)) hx
    rw [sec_map_comp, ← HomologicalComplex.comp_f, ψ.hom_inv_id, HomologicalComplex.id_f, sec_map_id] at this
    rw [this]
    exact map_zero _
end LateralTheory.EtaleFoundations.TwMulPf
