-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.exists_of_forgetFr_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T05:29:34.136479+00:00
-- url     : https://prove2.me/submissions/7ced39cf-838b-424c-8a8c-505204f87532

import Mathlib
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_RedPEqZeroOfDiv
import Definitions.hex_6a.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsDecorationExtensionAtPrimes
import Definitions.hex_5f.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSmulOfDecoEq
import Definitions.hex_c8.hex_19.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CardStabilizerForgetFr
import Theorems.hex_f6.hex_d8.Thm_GlobalTheory_Mem_Col2_isLiftFr_forgetFr
import Theorems.hex_63.hex_dc.Thm_GlobalTheory_TopStep_exists_of_isLiftFr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV GlobalTheory.TopStep
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {ST SG Q : Finset (HeightOneSpectrum (𝓞 E))}
namespace GlobalTheory.Mem.Col2
theorem _root_.solution (hd : Disjoint SG Q) {p q : DecoF E n ST SG Q} (h : forgetFr p = forgetFr q) (P : Q) :
    ∃ κ : GLint E n P.1, redGL n P.1 κ = 1 ∧ p.fr P = q.fr P * κ.1 := by
  have hn : (inRight SG P).1 ∉ SG := fun hP => Finset.disjoint_left.1 hd hP P.2
  have hq := isLiftFr_forgetFr q (inRight SG P) hn
  rw [← h] at hq
  have h3 := exists_of_isLiftFr (isLiftFr_forgetFr p (inRight SG P) hn) hq
  exact h3
end GlobalTheory.Mem.Col2
