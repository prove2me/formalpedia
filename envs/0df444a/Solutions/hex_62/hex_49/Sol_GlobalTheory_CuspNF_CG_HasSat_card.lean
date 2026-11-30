-- Prove2me | solution 1 for GlobalTheory.CuspNF.CG.HasSat.card
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T15:14:11.716646+00:00
-- url     : https://prove2.me/submissions/0bac4b95-135a-468c-a196-012d35f305ac

import Mathlib
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_ac.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatVecUOfIsSphericalU
import Definitions.hex_01.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__NotIsGenericDetRepTwo_461173a5118a9903
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DifferentiableAtChart
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Topology Matrix Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.LFun GlobalTheory.CuspRep
open scoped ContDiff Classical
open GlobalTheory GlobalTheory.CuspNF
variable (E : Type) [Field E] [NumberField E]
variable {E} {a : ℕ}
open GlobalTheory.CuspNF.CG
namespace GlobalTheory.CuspNF.CG
namespace HasSat
theorem _root_.solution {π : CG E a} {w : HeightOneSpectrum (𝓞 E)} {B : Multiset ℂˣ} (h : π.HasSat w B) :
    B.card = a := by
  induction π using Quotient.inductionOn
  exact HasSatGL.card h
end HasSat
end GlobalTheory.CuspNF.CG
