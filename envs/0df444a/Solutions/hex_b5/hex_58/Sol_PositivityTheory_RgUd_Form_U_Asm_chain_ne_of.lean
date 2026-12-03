-- Prove2me | solution 1 for PositivityTheory.RgUd.Form.U.Asm.chain_ne_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T03:57:08.758638+00:00
-- url     : https://prove2.me/submissions/af4a3e8a-487a-417c-805a-09594057ccee

import Definitions.hex_3f.hex_d4.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_UnitaryHypotheses_AtomEqZero
import Definitions.hex_62.hex_5e.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_UnitaryHypotheses_QIterSurjective
import Definitions.hex_9e.hex_15.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_UnitaryHypotheses_ExistsOrthOfFinset
import Definitions.hex_9d.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactOpenSubgroupsBasisStatement
import Definitions.hex_e2.hex_96.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_UnitaryHypotheses_TwistedKernelFormsNonvanishing
import Theorems.hex_92.hex_a1.Thm_PositivityTheory_RgUd_Form_U_Asm_chain_rad
import Theorems.hex_e1.hex_6c.Thm_PositivityTheory_RgUd_Form_U_Asm_derChar_def
import Theorems.hex_90.hex_36.Thm_PositivityTheory_RgUd_Form_U_Asm_lvlChar_def
import Theorems.hex_2c.hex_e1.Thm_PositivityTheory_RgUd_Form_U_Asm_twKer_derUnip_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.BZMir GlobalTheory.LocGL GlobalTheory.BZMir.Leib
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.U PositivityTheory.RgUd.Form.U.Asm
open PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.U PositivityTheory.RgUd
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable (hUD : UDens k) (hUA : UAtom k) {ψ : AddChar k Circle} (hψc : Continuous ψ) (hψ1 : ψ ≠ 1) {N : ℕ}
  {V : Type} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin N) k) V) (hs : IsSmooth π)
  (B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ)
namespace PositivityTheory.RgUd.Form.U.Asm
theorem _root_.solution (hB : IsInvForm π B) (d n' : ℕ) (hd : d + 1 ≤ N) (hn' : n' + d < N)
    (hne : twKer π (derUnip k N n') (derChar k ψ N n') ≠ ⊤) : ∃ v, chain hUD hψc hψ1 π hs B d v v ≠ 0 := by
  by_contra hall
  push_neg at hall
  apply hne
  rw [eq_top_iff]
  intro v _
  have hv := chain_rad hUD hψc hψ1 π hs B hB d hd v (hall v)
  rw [lvlChar_def] at hv
  rw [derChar_def]
  exact twKer_derUnip_le ψ π (a := N - d) (b := n') (x := N - d - 1) (y := n') (by omega) (by omega) (by omega) hv
end PositivityTheory.RgUd.Form.U.Asm
