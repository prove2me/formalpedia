-- Prove2me | solution 1 for Formalism.L2.SG.Pf.EquivPf.nset_loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T06:07:57.295032+00:00
-- url     : https://prove2.me/submissions/cc635d6f-3cef-4679-bc06-71692bd86558

import Mathlib
import Definitions.hex_4f.hex_c2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocFactorPf
import Definitions.hex_90.hex_56.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_L2SGPhiOfNeZeroAndLtInfty
import Definitions.hex_28.hex_9f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_EquivPf
import Theorems.hex_04.hex_e3.Thm_Formalism_L2_SG_Pf_EquivPf_frame_of_tr
import Theorems.hex_fd.hex_ad.Thm_Formalism_L2_SG_Pf_EquivPf_Qm_of_tr
import Theorems.hex_a9.hex_7d.Thm_Formalism_L2_SG_Pf_EquivPf_Qi_of_tr
import Theorems.hex_ab.hex_c0.Thm_P2M_Formalism_L2_SG_Pf_EquivPf_inN_scale__59bf43ae473a
import Theorems.hex_4e.hex_7f.Thm_Formalism_L2_SG_Pf_WFL_conj_mem_Nset
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocWSOf Formalism.L2.SG.Pf.Choice
open Formalism.QuantumDeterminants Formalism.L2.SG.Pf.WFL
open Matrix
set_option linter.unusedVariables false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.EquivPf
variable {k r : ℕ}
namespace Formalism.L2.SG.Pf.EquivPf
theorem _root_.solution {n : ℕ} (hn : n = 2 * r + k + 1) (ε : Fin n → Bool) (Q : Matrix (Fin n) (Fin (2 * r + k + 1)) ℂ)
    (Qi : Matrix (Fin (2 * r + k + 1)) (Fin n) ℂ) (h1 : Qi * Q = 1) (h2 : Q * Qi = 1)
    (hg : Qᴴ * Formalism.REAL.Jm ε * Q = Hpk k r) (e : Fin r → Fin n → ℂ) (c : Fin r → ℂ) (hc : ∀ a, c a ≠ 0)
    (hcolE : ∀ a, Q *ᵥ Pi.single (eI k r a) 1 = c a • e a) (z : Fin n → ℂ)
    {s : Matrix (Fin n) (Fin n) ℂ} (hU : sᴴ * Formalism.REAL.Jm ε * s = Formalism.REAL.Jm ε) (hN : InN ε e z s) :
    Qi * s * Q ∈ Nset k r := by
  subst hn
  have hF := frame_of_tr hg
  have hE : (fun a => Q *ᵥ bvec (eI k r a)) = fun a => c a • e a := funext fun a => hcolE a
  have hN' : InN ε (fun a => Q *ᵥ bvec (eI k r a)) (Q *ᵥ bvec (wI k r (Fin.last k))) s := by
    rw [hE]
    obtain ⟨⟨ha, -⟩, hy⟩ := inN_scale' ε e c hc z s hN
    refine ⟨⟨ha, ?_⟩, hy⟩
    apply hy
    intro a
    rw [← hE]
    exact hF.ez a
  have h := conj_mem_Nset hF ⟨1, by rw [one_smul]⟩ hU hN'
  rwa [Qm_of_tr, Qi_of_tr h2 hg] at h
end Formalism.L2.SG.Pf.EquivPf
