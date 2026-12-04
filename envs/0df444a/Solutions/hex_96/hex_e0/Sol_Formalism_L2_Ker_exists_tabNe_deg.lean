-- Prove2me | solution 1 for Formalism.L2.Ker.exists_tabNe_deg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T07:17:46.554494+00:00
-- url     : https://prove2.me/submissions/2dd4695f-ace0-4c54-82f9-5c2fb5f71497

import Mathlib
import Definitions.hex_bb.hex_6a.Def_Formalism_LocalToGlobal_KernelLattices_RatKDeg
import Definitions.hex_d9.hex_02.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_JetsRationalOfKernelRationality
import Definitions.hex_30.hex_6d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ColInst
import Definitions.hex_c2.hex_33.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_RatKDeg
import Theorems.hex_df.hex_6a.Thm_Formalism_L2_Ker_exists_tabNe_step
import Theorems.hex_dc.hex_5d.Thm_Formalism_L2_Ker_jet_local_rationality
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Th1.H Formalism.MainNotions
open Classical
namespace Formalism.L2.Ker
theorem _root_.solution {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (u : Pr.Word) (i : ℕ) :
    ∃ J : (DVar X.Tau (R.N i) (R.N (i + 1)) →₀ ℕ) → X.K, (∀ m, (¬ ∀ τ, degAt m τ = stepDeg W u i τ) → J m = 0) ∧ TabNe (W.lamTrue u i) (nuLast W u i) J := by
  obtain ⟨J, P, hP, hne⟩ := exists_tabNe_step W u i
  refine ⟨fun m => if ∀ τ, degAt m τ = stepDeg W u i τ then J m else 0, fun m hm => if_neg hm, P, hP, ?_⟩
  have e : jetMap (fun m => if ∀ τ, degAt m τ = stepDeg W u i τ then J m else 0) (nuLast W u i) P = jetMap J (nuLast W u i) P :=
    jet_local_rationality X.K X.Tau _ _ (W.lamTrue u i) (nuLast W u i) _ J (fun m hm => if_pos hm) P hP
  rw [e]
  exact hne
end Formalism.L2.Ker
