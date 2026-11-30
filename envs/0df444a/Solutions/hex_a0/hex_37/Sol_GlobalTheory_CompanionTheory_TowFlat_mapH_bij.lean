-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TowFlat.mapH_bij
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:52:48.008007+00:00
-- url     : https://prove2.me/submissions/cb9f7f5d-e894-4204-be33-e5cd0b0132d7

import Mathlib
import Definitions.hex_3f.hex_84.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalSystemQuotients_FlatL
import Definitions.hex_f2.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MapHCompEqSmul
import Definitions.hex_9a.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MkOfMemB

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CrystallineSemistableComparison CrystallineSemistableComparison.Tw CrystallineSemistableComparison.Ls GlobalTheory.CompanionTheory.LsRho
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TowFlat
variable {W : Type} [CommRing W]
namespace GlobalTheory.CompanionTheory.TowFlat
theorem _root_.solution {K L : Cx.{1} W} (φ : Cx.Hom K L (RingHom.id W)) (h : ∀ i, Function.Bijective (φ.f i))
    (j : ℕ) : Function.Bijective (φ.mapH j) := by
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    have hb : φ.f j z.1 ∈ L.B j := mem_B_of_mk (φ.mapZ j z) hx
    refine mk_of_mem_B z ?_
    cases j with
    | zero =>
      have e : φ.f 0 z.1 = 0 := hb
      have e' : z.1 = 0 := (h 0).1 (by rw [e, map_zero])
      rw [e']
      exact Submodule.zero_mem _
    | succ j =>
      obtain ⟨y, hy⟩ := hb
      obtain ⟨y, rfl⟩ := (h j).2 y
      exact ⟨y, (h (j + 1)).1 (by rw [← φ.comm, hy])⟩
  · intro x
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨y, hy⟩ := (h j).2 z.1
    have hd : K.d j y = 0 := by
      apply (h (j + 1)).1
      have hz : L.d j z.1 = 0 := z.2
      rw [map_zero, ← φ.comm, hy, hz]
    refine ⟨Submodule.Quotient.mk ⟨y, hd⟩, ?_⟩
    change Submodule.Quotient.mk (φ.mapZ j ⟨y, hd⟩) = Submodule.Quotient.mk z
    congr 1
    exact Subtype.ext hy
end GlobalTheory.CompanionTheory.TowFlat
