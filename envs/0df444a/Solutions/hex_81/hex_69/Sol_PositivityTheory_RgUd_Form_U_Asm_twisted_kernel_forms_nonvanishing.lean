-- Prove2me | solution 1 for PositivityTheory.RgUd.Form.U.Asm.twisted_kernel_forms_nonvanishing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T04:02:32.563176+00:00
-- url     : https://prove2.me/submissions/4c3450c0-02b3-402e-b8d5-c2a87bb028f3

import Definitions.hex_3f.hex_d4.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_UnitaryHypotheses_AtomEqZero
import Definitions.hex_62.hex_5e.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_UnitaryHypotheses_QIterSurjective
import Definitions.hex_9e.hex_15.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_UnitaryHypotheses_ExistsOrthOfFinset
import Definitions.hex_9d.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactOpenSubgroupsBasisStatement
import Definitions.hex_e2.hex_96.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_UnitaryHypotheses_TwistedKernelFormsNonvanishing
import Theorems.hex_59.hex_66.Thm_PositivityTheory_RgUd_Form_U_Asm_chain_kills
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_f7.hex_bf.Thm_PositivityTheory_RgUd_Form_U_Asm_atom_eq_self
import Theorems.hex_2f.hex_bc.Thm_PositivityTheory_RgUd_Form_U_Asm_atom_spec
import Theorems.hex_32.hex_4c.Thm_PositivityTheory_RgUd_Form_U_Asm_chain_lvl
import Theorems.hex_81.hex_5c.Thm_PositivityTheory_RgUd_Form_U_Asm_twKer_mono
import Theorems.hex_b3.hex_82.Thm_PositivityTheory_RgUd_Form_U_Asm_unipB_le_colFix_one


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
include hUA
namespace PositivityTheory.RgUd.Form.U.Asm
theorem _root_.solution (hUS : USplit k) (hB : IsInvForm π B) :
    ∀ e d, d + e + 1 = N → (∃ v, chain hUD hψc hψ1 π hs B d v v ≠ 0) →
      ∃ n', n' + d + 1 ≤ N ∧ twKer π (derUnip k N n') (derChar k ψ N n') ≠ ⊤
  | 0, d, hde, ⟨v, hv⟩ => by
    refine ⟨0, by omega, fun htop => hv ?_⟩
    have hK := chain_kills hUD hψc hψ1 π hs B hB d (by omega)
    have e1 : N - d = 1 := by omega
    rw [e1] at hK
    refine hK v ?_ v
    have hle : twKer π (derUnip k N 0) (derChar k ψ N 0) ≤ twKer π (derUnip k N 1) (lvlChar k ψ N 1) :=
      twKer_mono π _ _ (le_inf inf_le_left (inf_le_left.trans (unipB_le_colFix_one N))) fun u => rfl
    exact hle (htop ▸ Submodule.mem_top)
  | e + 1, d, hde, ⟨v, hv⟩ => by
    have hd2 : d + 2 ≤ N := by omega
    by_cases h0 : ∀ w, chain hUD hψc hψ1 π hs B (d + 1) w w = 0
    · have hA := atom_eq_self hUD hUA hψc hψ1 π hs B hUS hB d hd2 h0
      obtain ⟨-, -, -, hK, -⟩ := atom_spec hUD hUA hψc hψ1 π hs B d hd2 (chain_lvl hUD hψc hψ1 π hs B hB d hd2)
      refine ⟨N - 2 - d + 1, by omega, fun htop => hv ?_⟩
      have hmem : v ∈ DerKer k ψ π (N - 2 - d) := by
        unfold DerKer
        rw [htop]
        exact Submodule.mem_top
      have := hK v hmem v
      rwa [hA] at this
    · push_neg at h0
      obtain ⟨n', hn', hne⟩ := solution hUS hB e (d + 1) (by omega) h0
      exact ⟨n', by omega, hne⟩
end PositivityTheory.RgUd.Form.U.Asm
