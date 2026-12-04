-- Prove2me | solution 1 for P2M_GlobalTheory_HodgeCoh_omegaTrace_comp_omegaPull___4f0f80c80e67
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T19:57:08.226843+00:00
-- url     : https://prove2.me/submissions/c8e54fbf-ada8-4771-84f6-a49d3ed0575c

import Mathlib
import Definitions.hex_bf.hex_49.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_OmegaPullOmegaTraceOfSecTraceOne
import Definitions.hex_30.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HodgePullHodgePull
import Definitions.hex_41.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FormResFormPullFormPull
import Theorems.hex_d4.hex_97.Thm_P2M_GlobalTheory_HodgeCoh_hom_ext___5d0f23f3336e
import Theorems.hex_6b.hex_43.Thm_GlobalTheory_HodgeCoh_secTrace_restrict
import Theorems.hex_83.hex_69.Thm_GlobalTheory_HodgeCoh_trace_pull_app_lhs
import Theorems.hex_6d.hex_de.Thm_GlobalTheory_HodgeCoh_trace_pull_app_rhs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Opposite ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.HodgeCoh GlobalTheory.CechDR
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HodgeCoh
namespace GlobalTheory.HodgeCoh
theorem _root_.solution {k : Type} [CommRing k] {X X' : Scheme.{0}} {s : X ⟶ Sp k}
    {s' : X' ⟶ Sp k} {f : X' ⟶ X} [IsFinite f] [Etale f] (hf : f ≫ s = s') (V : X.Opens)
    (hg : f ∣_ V ≫ V.ι ≫ s = (f ⁻¹ᵁ V).ι ≫ s') (j : ℕ) :
    omegaTrace hf j ≫ omegaPull (f := V.ι) (s' := V.ι ≫ s) rfl j =
      pushRestrict s' f V j ≫ (Scheme.Modules.pushforward V.ι).map (omegaTrace hg j) := by

  refine hom_ext_ι V _ _ fun U hU hUV y ↦ ?_
  have hU' : IsAffineOpen (V.ι ⁻¹ᵁ U) :=
    hU.preimage_of_isOpenImmersion V.ι (by rw [Scheme.Opens.opensRange_ι]; exact hUV)
  have hle : (f ∣_ V) ⁻¹ᵁ (V.ι ⁻¹ᵁ U) ≤ (f ⁻¹ᵁ V).ι ⁻¹ᵁ (f ⁻¹ᵁ U) := by
    rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, morphismRestrict_ι]
  obtain ⟨z, rfl⟩ := toOm_surjective (s := s') (j := j) (hU.preimage f) y
  refine formOm_induction (P := fun z ↦ (omegaTrace hf j ≫ omegaPull (f := V.ι) (s' := V.ι ≫ s) rfl j).app U (toOm s' j (f ⁻¹ᵁ U) z) =
      (pushRestrict s' f V j ≫ (Scheme.Modules.pushforward V.ι).map (omegaTrace hg j)).app U
        (toOm s' j (f ⁻¹ᵁ U) z)) hf hU ?_ (fun y z hy hz ↦ ?_) (fun b' x ↦ ?_) z
  · erw [map_zero, map_zero, map_zero]
  · erw [map_add, map_add, map_add]; exact congrArg₂ (· + ·) hy hz

  · rw [trace_pull_app_lhs hf V j hU, trace_pull_app_rhs hf V hg j hU' hle,
      secTrace_restrict V hU hUV hU' hle b']
end GlobalTheory.HodgeCoh
