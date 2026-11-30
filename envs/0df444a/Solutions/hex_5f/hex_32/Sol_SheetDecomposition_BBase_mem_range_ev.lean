-- Prove2me | solution 1 for SheetDecomposition.BBase.mem_range_ev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T00:30:11.86121+00:00
-- url     : https://prove2.me/submissions/e66d5960-f4a3-4e99-8fd7-0c0c5ae6360c

import Mathlib
import Definitions.hex_4b.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EtaleLocalizationAtPrimeTensorOfLowHeight
import Definitions.hex_ff.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtFractionNoetherianClosed
import Definitions.hex_61.hex_92.Def_Development_WeilBound_CoreStatements_VolumeEquality_PrimeIdealOfFromSpec
import Theorems.hex_0d.hex_27.Thm_SheetDecomposition_BBase_exists_frac
import Theorems.hex_22.hex_d9.Thm_SheetDecomposition_BBase_primeIdealOf_fromSpec
import Theorems.hex_35.hex_58.Thm_SheetDecomposition_BBase_fromSpec_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open SheetDecomposition SheetDecomposition.BBase
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
namespace SheetDecomposition.BBase
theorem _root_.solution {U : X.Opens} (hU : IsAffineOpen U) (hg : genPt ξ ∈ U) (hs : ∀ q ∈ U, genPt ξ ⤳ q)
    {a : Ω} (ha : ∀ q (hq : q ∈ U), a ∈ regAt ξ ⟨q, hs q hq⟩) : a ∈ (ev ξ U hg).range := by
  let I : Ideal Γ(X, U) :=
    { carrier := {t | ev ξ U hg t * a ∈ (ev ξ U hg).range}
      add_mem' := fun {t t'} ht ht' => by
        show ev ξ U hg (t + t') * a ∈ (ev ξ U hg).range
        rw [map_add, add_mul]; exact add_mem ht ht'
      zero_mem' := by
        show ev ξ U hg 0 * a ∈ (ev ξ U hg).range
        rw [map_zero, zero_mul]; exact zero_mem _
      smul_mem' := fun c t ht => by
        show ev ξ U hg (c * t) * a ∈ (ev ξ U hg).range
        rw [map_mul, mul_assoc]; exact mul_mem ⟨c, rfl⟩ ht }
  by_cases hI : I = ⊤
  · have : (1 : Γ(X, U)) ∈ I := hI ▸ Submodule.mem_top
    have h1 : ev ξ U hg 1 * a ∈ (ev ξ U hg).range := this
    rwa [map_one, one_mul] at h1
  · obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal I hI
    let y : PrimeSpectrum Γ(X, U) := ⟨m, hm.isPrime⟩
    have hy := fromSpec_mem hU y
    obtain ⟨s, t, ht, e⟩ := exists_frac hU ⟨_, hs _ hy⟩ hy hg (ha _ hy)
    rw [primeIdealOf_fromSpec hU y hy] at ht
    exact absurd (hIm (show ev ξ U hg t * a ∈ (ev ξ U hg).range from ⟨s, e.symm⟩)) ht
end SheetDecomposition.BBase
