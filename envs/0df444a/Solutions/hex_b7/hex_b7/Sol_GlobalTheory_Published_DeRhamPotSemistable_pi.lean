-- Prove2me | solution 1 for GlobalTheory.Published.DeRhamPotSemistable.pi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T07:52:49.644567+00:00
-- url     : https://prove2.me/submissions/5272d21e-afe7-495f-a24a-ca1f176244dc

import Mathlib
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_f7.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteDimensionalWdSpace
import Definitions.hex_6e.hex_90.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSstResToOfIsPst
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Theorems.hex_c6.hex_9d.Thm_GlobalTheory_Published_DeRhamPotSemistable_of_coords

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module GlobalTheory.Pst
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.DeRhamPotSemistable
open GlobalTheory.PstCoeff
variable (h : DeRhamPotSemistable) {l : ℕ} [Fact l.Prime] {P : LocPrime l} {AI : LocAinf l P}
  (T : LocTied l P AI) {K : FinExt l}
include h T
namespace GlobalTheory.Published.DeRhamPotSemistable
theorem _root_.solution {LL : FinExt l} {m : ℕ} (ρ : Representation ↥LL.1 ↥(GK K) (Fin m → ↥LL.1))
    (hc : ∀ v, Continuous fun g => ρ g v) (hV : IsDR (P.PD K) ρ) : IsPst P ρ :=
  haveI := LL.2
  h.of_coords T ρ (fun v f => (LinearMap.continuous_of_finiteDimensional f).comp (hc v)) hV
end GlobalTheory.Published.DeRhamPotSemistable
