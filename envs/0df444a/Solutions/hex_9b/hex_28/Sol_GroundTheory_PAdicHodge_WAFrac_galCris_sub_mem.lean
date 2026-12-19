-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WAFrac.galCris_sub_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T00:08:22.58347+00:00
-- url     : https://prove2.me/submissions/1de079ba-4f03-4f5e-851f-bff3b0f46d8b

import Mathlib
import Definitions.hex_7f.hex_ab.Def_GroundTheory_PAdicHodge_WAFracAnnCris
import Definitions.hex_18.hex_84.Def_GroundTheory_PAdicHodge_AnnNormAcrisToAnnPosBig
import Theorems.hex_96.hex_d6.Thm_GroundTheory_PAdicHodge_ACris_galCris_of
import Theorems.hex_08.hex_83.Thm_GroundTheory_PAdicHodge_PhiModule_UnitOrd_map_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.WAFrac
open Laurent Filter Topology UniformSpace
open _root_.WittVector WittTilt WAEval TeichLift PhiGamma ACris
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝔸" => Localization.Away (p : AInf ℂ_[p] p)
variable {ρ0 : Set.Ioo (0 : ℝ) 1} {σ0 : Set.Ioc (0 : ℝ) ρ0}
variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)} (hσ : (p : ℝ)⁻¹ ≤ σ0)
set_option maxHeartbeats 1600000
namespace GroundTheory.PAdicHodge.WAFrac
theorem _root_.solution {a : ACris ℂ_[p] p} {c : ACrisZero ℂ_[p] p} {N : ℕ} (σ : Gal(PadicAlgCl p/K))
    (hc : a - algebraMap _ (ACris ℂ_[p] p) c ∈ Ideal.span {(p : ACris ℂ_[p] p) ^ N}) :
    galCris σ a - algebraMap _ (ACris ℂ_[p] p) (σ • c) ∈ Ideal.span {(p : ACris ℂ_[p] p) ^ N} := by
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.1 hc
  refine Ideal.mem_span_singleton'.2 ⟨galCris σ d, ?_⟩
  have e : algebraMap _ (ACris ℂ_[p] p) (σ • c) = galCris σ (algebraMap _ (ACris ℂ_[p] p) c) := by
    rw [AdicCompletion.algebraMap_apply, AdicCompletion.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply, RingHom.id_apply, galCris_of]
  rw [e, ← map_sub, ← hd, map_mul, map_pow, map_natCast]
end GroundTheory.PAdicHodge.WAFrac
