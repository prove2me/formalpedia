-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.FamRec.wUnit_erase
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T17:22:17.437704+00:00
-- url     : https://prove2.me/submissions/691461e9-b709-448d-9d81-daa330b6c822

import Definitions.hex_19.hex_08.Def_Formalism_LocalToGlobal_GlobalTheory_FamRec
import Definitions.hex_63.hex_73.Def_Formalism_LocalToGlobal_GlobalTheory_FamRecP
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_57.hex_72.Thm_Formalism_LFunctionChainParameters_slopeLatticeData_wUnit_mul
import Theorems.hex_72.hex_e0.Thm_Formalism_LFunctionChainParameters_slopeLatticeData_wUnit_one
import Theorems.hex_e5.hex_5e.Thm_Formalism_LFunctionChainParameters_slopeLatticeData_wUnit_other
import Theorems.hex_32.hex_a8.Thm_Formalism_LFunctionChainParameters_slopeLatticeData_wUnit_zpow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.FamRec
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.HN Formalism.LFunctionChainParameters
variable {K V : Type} [Field K] [NumberField K] [AddCommGroup V] [Module K V] [Module (𝓞 K) V]
  [IsScalarTower (𝓞 K) K V]
local notation "FI" => FractionalIdeal (nonZeroDivisors (𝓞 K)) K
namespace Formalism.L2.GlobalTheoryTheory.FamRec
theorem _root_.solution (w : slopeLatticeData.FinPl K) (τ : slopeLatticeData.FinPl K →₀ ℤ) : slopeLatticeData.WUnit w.1 (slopeLatticeData.idealPow (τ.erase w)) := by
  have := w.2.isPrime
  unfold slopeLatticeData.idealPow Finsupp.prod
  refine Finset.prod_induction _ (fun J => slopeLatticeData.WUnit w.1 J) (fun a b ha hb => slopeLatticeData.wUnit_mul w.1 ha hb)
    (slopeLatticeData.wUnit_one w.1) (fun w' hw' => ?_)
  have hne : w' ≠ w := by
    intro h
    rw [h, Finsupp.mem_support_iff, Finsupp.erase_same] at hw'
    exact hw' rfl
  exact slopeLatticeData.wUnit_zpow w.1 (slopeLatticeData.wUnit_other w w' hne) _
end Formalism.L2.GlobalTheoryTheory.FamRec
