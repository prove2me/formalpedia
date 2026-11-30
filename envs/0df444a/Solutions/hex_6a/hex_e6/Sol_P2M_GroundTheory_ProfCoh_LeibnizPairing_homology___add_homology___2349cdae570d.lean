-- Prove2me | solution 1 for P2M_GroundTheory_ProfCoh_LeibnizPairing_homology___add_homology___2349cdae570d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:45:32.104681+00:00
-- url     : https://prove2.me/submissions/d32bb905-7390-4d0a-9372-2cd073be65c9

import Mathlib
import Definitions.hex_f9.hex_e3.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_HomApplyHomApplyEqOfCompEq
import Definitions.hex_85.hex_b9.Def_GroundTheory_ProfiniteCohomology_FilteredHomology
import Definitions.hex_c5.hex_7a.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_Pairing
import Theorems.hex_47.hex_85.Thm_P2M_GroundTheory_ProfCoh_LeibnizPairing_homology_homology__dae187d8c8b7
import Theorems.hex_cc.hex_6e.Thm_P2M_GroundTheory_ProfCoh___homology__of_lift_0791a8bb8126
import Theorems.hex_7e.hex_31.Thm_GroundTheory_ProfCoh_exists_cycles_f_eq_d
import Theorems.hex_19.hex_7b.Thm_GroundTheory_ProfCoh_cochainsMapAlong_id
import Theorems.hex_b4.hex_b2.Thm_GroundTheory_ProfCoh_cochainsMapAlong_zero
import Theorems.hex_1f.hex_3e.Thm_GroundTheory_ProfCoh_cohomologyMapAlong_id
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.ProfCoh.cochainsMapAlong_id
attribute [local simp] GroundTheory.ProfCoh.cochainsMapAlong_zero
attribute [local simp] GroundTheory.ProfCoh.cohomologyMapAlong_id
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer


attribute [local simp] GroundTheory.ProfCoh.LeibnizPairing.homology_homologyπ

set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory Limits
universe u
variable {k : Type u} [CommRing k]
variable {SM SN : ShortComplex (CochainComplex (ModuleCat.{u} k) ℕ)}
  {P : CochainComplex (ModuleCat.{u} k) ℕ}
variable (μ : LeibnizPairing SM.X₂ SN.X₂ P) (μ₁ : LeibnizPairing SM.X₁ SN.X₃ P)
  (μ₃ : LeibnizPairing SM.X₃ SN.X₁ P)
namespace GroundTheory.ProfCoh
namespace LeibnizPairing
theorem _root_.solution
    (h₁₂ : ∀ {r s n : ℕ} (h : r + s = n) (x : SM.X₁.X r) (y : SN.X₂.X s),
      μ.μ h ((SM.f.f r).hom x) y = μ₁.μ h x ((SN.g.f s).hom y))
    (h₂₃ : ∀ {r s n : ℕ} (h : r + s = n) (x : SM.X₂.X r) (y : SN.X₁.X s),
      μ.μ h x ((SN.f.f s).hom y) = μ₃.μ h ((SM.g.f r).hom x) y)
    (hSM : SM.ShortExact) (hSN : SN.ShortExact) {r s n : ℕ} (h₁ : r + 1 + s = n + 1)
    (h₃ : r + (s + 1) = n + 1) (x : SM.X₃.homology r) (y : SN.X₃.homology s) :
    μ₁.homology h₁ (hSM.δ r (r + 1) rfl x) y +
      (-1 : k) ^ r • μ₃.homology h₃ x (hSN.δ s (s + 1) rfl y) = 0 := by
  obtain ⟨x₃, rfl⟩ := homologyπ_hom_surjective _ r x
  obtain ⟨y₃, rfl⟩ := homologyπ_hom_surjective _ s y
  have hSMr := (HomologicalComplex.shortExact_iff_degreewise_shortExact SM).1 hSM r
  have hSNs := (HomologicalComplex.shortExact_iff_degreewise_shortExact SN).1 hSN s
  obtain ⟨x₂, hx₂⟩ : ∃ x₂ : SM.X₂.X r, (SM.g.f r).hom x₂ = (SM.X₃.iCycles r).hom x₃ :=
    (ModuleCat.epi_iff_surjective _).1 hSMr.epi_g _
  obtain ⟨y₂, hy₂⟩ : ∃ y₂ : SN.X₂.X s, (SN.g.f s).hom y₂ = (SN.X₃.iCycles s).hom y₃ :=
    (ModuleCat.epi_iff_surjective _).1 hSNs.epi_g _
  obtain ⟨x₁, hx₁⟩ := exists_cycles_f_eq_d hSM r x₃ x₂ hx₂
  obtain ⟨y₁, hy₁⟩ := exists_cycles_f_eq_d hSN s y₃ y₂ hy₂
  rw [δ_homologyπ_of_lift hSM r x₃ x₂ hx₂ x₁ hx₁, δ_homologyπ_of_lift hSN s y₃ y₂ hy₂ y₁ hy₁,
    μ₁.homology_homologyπ, μ₃.homology_homologyπ, ← map_smul, ← map_add]
  have hn : n = r + s := by omega
  subst hn
  have e : μ₁.cycles h₁ x₁ y₃ + (-1 : k) ^ r • μ₃.cycles h₃ x₃ y₁ =
      (P.toCycles (r + s) (r + s + 1)).hom (μ.μ rfl x₂ y₂) := by
    apply iCycles_hom_injective P
    rw [map_add, map_smul, LeibnizPairing.iCycles_cycles, LeibnizPairing.iCycles_cycles,
      iCycles_toCycles_hom_apply, μ.leibniz, ← hx₁, ← hy₁, h₁₂, h₂₃, hx₂, hy₂]
  rw [e, homologyπ_toCycles_hom_apply]
end LeibnizPairing
end GroundTheory.ProfCoh
