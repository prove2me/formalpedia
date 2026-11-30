-- Prove2me | solution 1 for PositivityTheory.RgUd.Form.U.Asm.twKer_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:02:11.381395+00:00
-- url     : https://prove2.me/submissions/29653c79-67d8-4d9c-87f8-66b426ff51f9

import Definitions.hex_e3.hex_00.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_DerKer
import Definitions.hex_38.hex_56.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_UnitaryHypotheses_BlkAtApply
import Definitions.hex_8e.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedJacquetPhiMinusEquiv
import Definitions.hex_48.hex_1a.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_UnitaryHypotheses_UnipBLeColFixOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.BZMir GlobalTheory.LocGL
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.U PositivityTheory.RgUd.Form.U.Asm
open PositivityTheory.RgUd.Form
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
namespace PositivityTheory.RgUd.Form.U.Asm
theorem _root_.solution (ρ : Representation ℂ G V) {N₁ N₂ : Subgroup G} (θ₁ : N₁ →* ℂˣ) (θ₂ : N₂ →* ℂˣ) (hN : N₁ ≤ N₂)
    (hθ : ∀ u : N₁, θ₂ ⟨u, hN u.2⟩ = θ₁ u) : twKer ρ N₁ θ₁ ≤ twKer ρ N₂ θ₂ := by
  apply Submodule.span_mono
  rintro w ⟨n, v, rfl⟩
  exact ⟨⟨n, hN n.2⟩, v, by rw [hθ]⟩
end PositivityTheory.RgUd.Form.U.Asm
