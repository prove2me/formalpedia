-- Prove2me | solution 1 for GlobalTheory.ThetaPull.pull_mem_indForms
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T05:39:08.197226+00:00
-- url     : https://prove2.me/submissions/701fd3b4-0ced-47c3-bce9-2d3fdab83015

import Mathlib
import Definitions.hex_57.hex_1e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__IsNormalisedOfIsDiscrete_4716b443fa233e01
import Definitions.hex_5d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CapCommuteRtInfGL
import Definitions.hex_ab.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsCsdOfCharOfRes
import Definitions.hex_0c.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_GlRelNegTAndQdet
import Definitions.hex_e7.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsNormalisedThetaSub
import Theorems.hex_90.hex_43.Thm_GlobalTheory_ThetaPull_thetaGL_leviEmb
import Theorems.hex_19.hex_40.Thm_GlobalTheory_ThetaPull_thetaGL_mem_unipRad
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_1b.hex_5e.Thm_GlobalTheory_CuspRep_toUnits_conj_PhiK
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Topology Matrix Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec
open scoped ContDiff
open GlobalTheory GlobalTheory.ThetaPull
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a : ℕ}
namespace GlobalTheory.ThetaPull
theorem _root_.solution {d N : ℕ} (h : ∑ _ : Fin d, a = N) (ρ : Fin d → CuspSub E a) {φ : Sm E N}
    (hφ : φ ∈ indForms h ρ) : pull E N φ ∈ indForms h fun i => thetaSub (ρ i.rev) := by
  refine ⟨fun u hu g => ?_, level_pull hφ.2.1, kfin_pull hφ.2.2.1, fun k g => ?_⟩
  · rw [pull_apply, map_mul]
    exact hφ.1 _ (thetaGL_mem_unipRad h _ hu) _
  · have key : (tensorForms ρ).map (LinearMap.funLeft ℂ ℂ fun (m : Fin d → GA E a) b => thetaA E a (m b.rev)) ≤
        tensorForms fun i => thetaSub (ρ i.rev) := by
      rw [tensorForms, Submodule.map_span_le]
      rintro _ ⟨ψ, rfl⟩
      exact Submodule.subset_span ⟨fun i => ⟨_, _, (ψ i.rev).2, rfl⟩, funext fun m =>
        Fintype.prod_equiv Fin.revPerm _ _ fun i => by
          obtain ⟨i, rfl⟩ := Fin.rev_surjective i
          change (ψ i.rev).1.1 (thetaA E a (m i.rev.rev)) = (ψ i.rev.rev.rev).1.1 (thetaA E a (m i.rev.rev))
          rw [Fin.rev_rev]⟩
    convert key ⟨_, hφ.2.2.2 (PhiK E N * k * (PhiK E N)⁻¹) (thetaGL N (cFin E) g), rfl⟩ using 2 with m
    rw [pull_apply, map_mul, map_mul, thetaA_infGL, thetaA_finGL, ← toUnits_conj_PhiK, thetaA, thetaGL_leviEmb]
    rfl
end GlobalTheory.ThetaPull
