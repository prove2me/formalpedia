-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.PFl.Fwd.exists_section
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:39:51.379207+00:00
-- url     : https://prove2.me/submissions/cf22031a-fc6d-487e-a6bb-ff743312da38

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_77.hex_32.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_UpVApply
import Definitions.hex_32.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagModelBaseProjectionPoints
import Definitions.hex_d4.hex_91.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlockMapFrameRestrictionRegular
import Theorems.hex_d4.hex_8e.Thm_GlobalTheory_CompanionTheory_Ar_PB_CPts_blockMap_base


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WMan
open GlobalTheory.CompanionTheory.Ar.PB.PFl
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.PFl GlobalTheory.CompanionTheory.Ar.PB.PFl.Fwd
open GlobalTheory.CompanionTheory.Ar.PB.CPts GlobalTheory.CompanionTheory.Ar.PB.ValRing
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {y : (Σ k, ι k) → Φ}
  {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N j : ℕ}
  {Kk : Type} [Fintype Kk] {ιk : Kk → Type} [∀ k, Fintype (ιk k)]
namespace GlobalTheory.CompanionTheory.Ar.PB.PFl.Fwd
theorem _root_.solution (M : FlagModel y Ψ N j) {κ : Kk → K} {v : (Σ k, ιk k) → Σ k, ι k} (hb : IsBlockMap κ v)
    (hr : ∀ k, (∀ p, M.blk p ≠ some k) → k ∈ Set.range κ) :
    ∃ (κ' : NonPluckerBlocks M.blk → Kk) (v' : (Σ k, baseIdx ι M.blk k) → Σ k, ιk k), IsBlockMap κ' v' ∧
      ∀ q, v (v' q) = ⟨q.1.1, q.2⟩ := by
  choose κ' hκ' using fun k : NonPluckerBlocks M.blk => hr k.1 k.2
  have hq : ∀ q : Σ k, baseIdx ι M.blk k, ∃ p, v p = ⟨q.1.1, q.2⟩ := fun q =>
    hb.2.2.2 ⟨q.1.1, q.2⟩ ⟨κ' q.1, hκ' q.1⟩
  choose v' hv' using hq
  refine ⟨κ', v', ⟨fun a b h => Subtype.ext (by rw [← hκ' a, ← hκ' b, h]), fun a b h => ?_, fun q => ?_, ?_⟩, hv'⟩
  · have h' := congrArg v h
    rw [hv', hv'] at h'
    exact (blockMap_base M).2.1 h'
  · refine hb.1 ?_
    rw [hκ', ← hb.2.2.1, hv']
  · rintro ⟨k, i⟩ ⟨⟨kb, hkb⟩, rfl⟩
    rcases hvq : v ⟨κ' ⟨kb, hkb⟩, i⟩ with ⟨k₂, i₂⟩
    have hk₂ : k₂ = kb := by
      have h1 := hb.2.2.1 ⟨κ' ⟨kb, hkb⟩, i⟩
      rw [hvq] at h1
      exact h1.trans (hκ' ⟨kb, hkb⟩)
    subst hk₂
    refine ⟨⟨⟨k₂, hkb⟩, i₂⟩, hb.2.1 ?_⟩
    rw [hv', hvq]
end GlobalTheory.CompanionTheory.Ar.PB.PFl.Fwd
