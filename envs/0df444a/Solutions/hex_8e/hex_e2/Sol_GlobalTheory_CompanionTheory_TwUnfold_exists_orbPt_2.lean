-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.TwUnfold.exists_orbPt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-30T16:40:07.851591+00:00
-- url     : https://prove2.me/submissions/27538e19-0dbd-4c9a-8526-f7d69536caf9

import Mathlib
import Definitions.hex_8f.hex_67.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_QuotIntegralZero
import Definitions.hex_e1.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralTsumEnormNeTop
import Definitions.hex_ce.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralKernelNeTop
import Theorems.hex_22.hex_c4.Thm_GlobalTheory_CompanionTheory_TwUnfold_map_repR
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_de.hex_af.Thm_PositivityTheory_Rg_Tf_Loc_twConj_mul_left


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Function PositivityTheory.Rg.Tf.Loc
open scoped ENNReal Pointwise
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TwUnfold
variable {G R : Type*} [Group G] [Group R]
variable {ι : R →* G} {θR : Monoid.End R} {δ : R} {H : Subgroup G}
namespace GlobalTheory.CompanionTheory.TwUnfold
theorem _root_.solution (hι : Injective ι) (hH : ∀ g, g ∈ H ↔ ∃ t, ι t = g ∧ twConj θR t δ = δ) {d : R}
    (hd : TwConjugate θR δ d) : ∃ q : ι.range ⧸ H.subgroupOf ι.range, orbPt ι θR δ q = d := by
  obtain ⟨g, rfl⟩ := hd
  let γ : ι.range := ⟨ι g⁻¹, g⁻¹, rfl⟩
  refine ⟨(γ : ι.range ⧸ H.subgroupOf ι.range), ?_⟩
  set q : ι.range ⧸ H.subgroupOf ι.range := (γ : ι.range ⧸ H.subgroupOf ι.range) with hq
  have h1 : (q.out : ι.range ⧸ H.subgroupOf ι.range) = γ := QuotientGroup.out_eq' q
  have h2 := QuotientGroup.eq.1 h1
  rw [Subgroup.mem_subgroupOf, hH] at h2
  obtain ⟨t, ht, htδ⟩ := h2
  have h3 : t = (repR ι q)⁻¹ * g⁻¹ := hι (by
    rw [ht, map_mul, map_inv, map_repR]
    rfl)
  have h4 : (repR ι q)⁻¹ = t * g := by rw [h3]; group
  rw [orbPt, h4]
  exact twConj_mul_left θR δ htδ g
end GlobalTheory.CompanionTheory.TwUnfold
