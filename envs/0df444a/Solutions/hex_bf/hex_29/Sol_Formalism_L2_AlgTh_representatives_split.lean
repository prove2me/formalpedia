-- Prove2me | solution 1 for Formalism.L2.AlgTh.representatives_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T01:51:12.527378+00:00
-- url     : https://prove2.me/submissions/4bf58a0e-2d59-4685-ac27-e2a32868016f

import Definitions.hex_2b.hex_4f.Def_Formalism_LocalToGlobal_AlgebraicTheory_DefsKer
import Definitions.hex_0d.hex_bd.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_ScalarConst
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
import Definitions.hex_02.hex_da.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_LinearSubstitutionDiagonal
import Theorems.hex_80.hex_94.Thm_Formalism_L2_AlgTh_RepsSplit_card
import Theorems.hex_31.hex_a4.Thm_Formalism_L2_AlgTh_KerA_card_dvd_prime
import Theorems.hex_92.hex_d3.Thm_Formalism_L2_Th1_H_repsExist


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.AlgTh
open Formalism.L2.Th1.H (matH IsLat IsReps opU sumU taylorMv relIdx imgLat repsExist)
open Formalism.L2.Th1.G (linSub)
open KerA
namespace Formalism.L2.AlgTh
theorem _root_.solution : RepsSplit := by
  intro V _ _ B Λ m₁ m₂ hcop hkill SB S₁ S₂ hB h1 h2
  exact ⟨RepsSplit_card V B Λ m₁ m₂ hcop hkill SB S₁ S₂ hB h1 h2,
    fun q hq hd => KerA.card_dvd_prime B Λ m₁ S₁ h1 q hq hd⟩
end Formalism.L2.AlgTh
