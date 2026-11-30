-- Prove2me | solution 1 for QEC.Coding.BDL26CSSDaviesLocality.weightedJump_supported
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-10T11:43:18.721197+00:00
-- url     : https://prove2.me/submissions/6670a19b-d621-449a-abed-8bed83739ce3

import Definitions.hex_b5.hex_03.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_Gibbs
import Definitions.hex_7f.hex_25.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_Incidence
import Definitions.hex_28.hex_2f.Def_QEC_Coding_CSS_DaviesLocality
import Definitions.hex_e3.hex_e5.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_DaviesLocality
import Theorems.hex_0e.hex_5c.Thm_QEC_Coding_BDL26CSSDaviesLocality_frequency_supported
import Theorems.hex_cd.hex_71.Thm_QEC_Coding_BDL26CSSDaviesLocality_jump_eq_sqrt_smul
import Theorems.hex_66.hex_83.Thm_QEC_Coding_CSSDaviesLocality_frequency_supported
import Theorems.hex_aa.hex_40.Thm_QEC_Coding_CSSGibbs_hamiltonian_symmetric
import Theorems.hex_f5.hex_9d.Thm_QEC_Semantics_FiniteSubsystem_supported_smul


set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26CSSDaviesLocality
open Classical BDL26FiniteTannerSquare BDL26CSSHamiltonian
open PauliSymplectic Semantics Locality Semantics.Davies
open scoped BigOperators
variable (S : OddScale) (n : Nat)
namespace QEC.Coding.BDL26CSSDaviesLocality
theorem _root_.solution (rate : CouplingIndex S n → Frequency S n → ℝ)
    (q : Physical S n) (a : CSSDaviesLocality.Axis) (ω : Frequency S n) :
    (subsystem S n q).OperatorSupportedOnRegister
      (hamiltonianJump (BDL26CSSHamiltonian.hamiltonian S n) (hamiltonian_symmetric S n)
        (fun qa : CouplingIndex S n => coupling S n qa.1 qa.2) rate ((q,a),ω)) := by
  rw [jump_eq_sqrt_smul]
  exact (subsystem S n q).supported_smul _ (frequency_supported S n q a ω.val)
end QEC.Coding.BDL26CSSDaviesLocality
