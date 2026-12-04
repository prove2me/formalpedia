-- Prove2me | solution 1 for Formalism.L2.Col.regModZX_of_card
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:33:13.068894+00:00
-- url     : https://prove2.me/submissions/b8f2f2e0-92cb-451c-825e-2b205d353f46

import Mathlib
import Definitions.hex_ba.hex_1d.Def_Formalism_LocalToGlobal_Columns_InvariantSubspaceCoordsX
import Definitions.hex_bb.hex_e4.Def_Formalism_LocalToGlobal_Columns_RowFormsNZ
import Definitions.hex_26.hex_72.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PDetAll
import Definitions.hex_45.hex_cc.Def_Formalism_LocalToGlobal_Columns_InvariantSubspaceNonzeroXOfRegular
import Theorems.hex_eb.hex_8b.Thm_Formalism_L2_Col_regModZX_of
import Theorems.hex_28.hex_15.Thm_Formalism_L2_Col_exists_separating_residues

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.DivisionValues
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S)
namespace Formalism.L2.Col
theorem _root_.solution (hX : X.Ok) (hPr : Pr.Ok) (hCh : Ch.Ok) (hW : W.Ok)
    (hpar : ∀ a : Fin (R.N R.m - 1), R.r ≤ a.val → Even (∑ τ, (W.sgTrue τ).w (posX R a))) (hg : ∀ i, 2 * X.f + 1 < Pr.g i)
    (hξ : XiSign Pr sel (mu : Chr X.F X.E X.K))
    (hsize : ∃ w1 ∈ Pr.vG 0, R.r * Nat.card (NumberField.Units.torsion X.E) < Nat.card (𝓞 X.E ⧸ w1.asIdeal)) :
    RegModZX W Ch sel mu := by
  obtain ⟨w1, h1, hs⟩ := hsize
  exact regModZX_of W Ch sel mu hX hPr hCh hW hpar hg hξ ⟨w1, h1, exists_separating_residues hX.conjE w1 R.r hs⟩
end Formalism.L2.Col
