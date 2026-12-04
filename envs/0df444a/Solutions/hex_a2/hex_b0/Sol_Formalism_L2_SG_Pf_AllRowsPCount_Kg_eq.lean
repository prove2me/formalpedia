-- Prove2me | solution 1 for Formalism.L2.SG.Pf.AllRowsPCount.Kg_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T20:19:08.987221+00:00
-- url     : https://prove2.me/submissions/8f0b67d7-d8ef-4e0e-8386-e2ac0cb61c6a

import Mathlib
import Definitions.hex_ce.hex_f9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsLab
import Definitions.hex_c9.hex_96.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsPCount
import Theorems.hex_c9.hex_37.Thm_Formalism_L2_SG_Pf_AllRowsPCount_Kg_dvd
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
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
open MonoidAlgebra
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AllRowsPCount
open Formalism.L2.SG.Pf.AllRowsGA Formalism.L2.SG.Pf.AllRowsTr
open Classical
open scoped TensorProduct
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.ArithmeticCylinders Formalism.L2.SG.HidaSetting Formalism.L2.SG.AllRowsOf Formalism.L2.SG.Pf.AllRowsTr Formalism.L2.SG.Pf.AllRowsWt
  Formalism.L2.SG.Pf.AllRowsEtOne Formalism.L2.SG.Pf.AllRowsKpp Formalism.L2.SG.Pf.AllRowsGA Formalism.L2.SG.Pf.AllRowsES
  Formalism.L2.SG.Pf.AllRowsRhoX Formalism.L2.SG.Pf.AllRowsFin Formalism.L2.SG.Pf.AllRowsEtAlg
variable {D : D7} (X : HidaSetting D)
namespace Formalism.L2.SG.Pf.AllRowsPCount
theorem _root_.solution (k : Fin 2) :
    X.B.I.Kg X.B.g = X.B.I.Kg (D.host.g (1 - k) ^ 1) ∩ X.B.I.Kg (D.host.g k ^ 1) := by
  rw [pow_one, pow_one]
  have hg : X.B.g = D.host.g (1 - k) * D.host.g k := by
    rw [X.g_eq]; fin_cases k
    · exact mul_comm _ _
    · rfl
  ext x
  constructor
  · intro hx
    rw [hg] at hx
    exact ⟨Kg_dvd X (dvd_mul_right _ _) hx, Kg_dvd X (dvd_mul_left _ _) hx⟩
  · rintro ⟨h1, h2⟩
    rw [hg]
    refine Formalism.L2.SG.AllRowsOf.Kg_inter X.B.I ?_ h1 h2
    refine (Nat.coprime_primes (D.host.g_prime _) (D.host.g_prime _)).2 ?_
    fin_cases k
    · exact D.host.g_ne.symm
    · exact D.host.g_ne
end Formalism.L2.SG.Pf.AllRowsPCount
