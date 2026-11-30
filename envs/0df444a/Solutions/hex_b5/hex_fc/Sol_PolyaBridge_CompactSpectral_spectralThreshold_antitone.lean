-- Prove2me | solution 1 for PolyaBridge.CompactSpectral.spectralThreshold_antitone
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:28:28.641631+00:00
-- url     : https://prove2.me/submissions/8397e1cc-155d-457a-8bb3-90eb2e8eadfd

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
noncomputable section
open PolyaBridge PolyaBridge.CompactSpectral
open Set
open scoped InnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
namespace PolyaBridge.CompactSpectral
theorem _root_.solution {T : H →L[ℝ] H} {j k : ℕ} (hjk : j ≤ k) :
    SpectralThreshold T k ⊆ SpectralThreshold T j := by
  intro s hs
  obtain ⟨hs0, e, he, ν, hν⟩ := hs
  have hInjective : Function.Injective (Fin.castLE hjk) := by
    intro i l h
    exact Fin.ext (congrArg (fun x : Fin k => x.val) h)
  refine ⟨hs0, (fun i : Fin j => e (Fin.castLE hjk i)),
    he.comp (Fin.castLE hjk) hInjective,
    (fun i : Fin j => ν (Fin.castLE hjk i)), ?_⟩
  intro i
  exact hν (Fin.castLE hjk i)
end PolyaBridge.CompactSpectral
