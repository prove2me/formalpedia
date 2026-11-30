-- Prove2me | solution 1 for GlobalTheory.WeilDeligne.TemperedSummand.isPurePair_of_retract
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T06:41:16.10416+00:00
-- url     : https://prove2.me/submissions/6687c4f5-acf4-4f21-8ee7-387161859d85

import Mathlib
import Definitions.hex_62.hex_17.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RestrictHomApply
import Definitions.hex_36.hex_f0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__LocalLanglandsGL_80fadadd04823059
import Definitions.hex_c2.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TemperedOfTemperedLpSum
import Theorems.hex_62.hex_4e.Thm_GlobalTheory_WeilDeligne_TemperedSummand_map_pow_apply_of_comm
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_84.hex_b7.Thm_GlobalTheory_WeilDeligne_map_absSpace_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.WeilDeligne GlobalTheory.WeilDeligne.PrimDecomp GlobalTheory.LocLanglands
open GlobalTheory GlobalTheory.WeilDeligne GlobalTheory.WeilDeligne.TemperedSummand
namespace GlobalTheory.WeilDeligne.TemperedSummand
theorem _root_.solution {V V' : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup V']
    [Module ℂ V'] {q : ℝ} {f N : Module.End ℂ V} {g M : Module.End ℂ V'} (s : V' →ₗ[ℂ] V)
    (p : V →ₗ[ℂ] V') (hps : ∀ v, p (s v) = v) (hsf : ∀ v, s (g v) = f (s v))
    (hsN : ∀ v, s (M v) = N (s v)) (hpf : ∀ v, p (f v) = g (p v)) (hpN : ∀ v, p (N v) = M (p v))
    (hp : IsPurePair q f N) : IsPurePair q g M := by
  have hs : ∀ r v, v ∈ absSpace g r → s v ∈ absSpace f r :=
    fun r v hv => map_absSpace_le s hsf r ⟨v, hv, rfl⟩
  have hp' : ∀ r v, v ∈ absSpace f r → p v ∈ absSpace g r :=
    fun r v hv => map_absSpace_le p hpf r ⟨v, hv, rfl⟩
  have hr : LinearMap.range p = ⊤ := LinearMap.range_eq_top.mpr fun v => ⟨s v, hps v⟩
  refine ⟨?_, fun i => ⟨fun v hv => ?_, fun v hv v' hv' hvv => ?_, fun v hv => ?_⟩⟩
  · rw [eq_top_iff, ← hr, LinearMap.range_eq_map, ← hp.1, Submodule.map_iSup]
    exact iSup_mono fun i => map_absSpace_le p hpf _
  · have h1 := hp' _ _ ((hp.2 i).1 (hs _ v hv))
    rw [map_pow_apply_of_comm p hpN, hps] at h1
    exact h1
  · have h1 : s v = s v' := (hp.2 i).2.1 (hs _ v hv) (hs _ v' hv') (by
      rw [← map_pow_apply_of_comm s hsN, ← map_pow_apply_of_comm s hsN, hvv])
    rw [← hps v, h1, hps]
  · obtain ⟨u, hu, huv⟩ := (hp.2 i).2.2 (hs _ v hv)
    refine ⟨p u, hp' _ u hu, ?_⟩
    rw [← map_pow_apply_of_comm p hpN, huv, hps]
end GlobalTheory.WeilDeligne.TemperedSummand
