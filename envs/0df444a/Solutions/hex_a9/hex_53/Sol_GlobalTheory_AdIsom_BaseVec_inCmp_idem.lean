-- Prove2me | solution 1 for GlobalTheory.AdIsom.BaseVec.inCmp_idem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:08:17.811269+00:00
-- url     : https://prove2.me/submissions/4bb6559e-cef0-485c-b16a-d6976b7736c2

import Mathlib
import Definitions.hex_c1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemHatIffOfSelfDual
import Definitions.hex_19.hex_44.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsAdelicGlueVectorOfGlueBaseData
import Theorems.hex_cf.hex_7d.Thm_GlobalTheory_AdIsom_idem_mem
import Theorems.hex_93.hex_15.Thm_GlobalTheory_AdIsom_idem_mul_self
import Theorems.hex_40.hex_e9.Thm_GlobalTheory_AdIsom_smul_mem_hat
import Theorems.hex_82.hex_0f.Thm_GlobalTheory_Member_PrincLevel_smul_mem_hat
import Theorems.hex_0f.hex_9c.Thm_GlobalTheory_PrincInLevel_smul_mem_hat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH NumberField IsDedekindDomain Matrix
open Formalism.L2.DIV (Pl)
open Formalism.IndefR.Lev (EAf)
open Formalism.IndefR.Datum (IsSelfDualC)
open GlobalTheory.IndefiniteRowSideFullHecke.FlatSpaceComponents GlobalTheory.AdIsom
open GlobalTheory.StdFrames hiding OA
open GlobalTheory.IdemSupport (cP)
open GlobalTheory GlobalTheory.AdIsom GlobalTheory.AdIsom.BaseVec
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.AdIsom.BaseVec
theorem _root_.solution {n : ℕ} {Λ : Submodule (𝓞 D.host.E) (Fin n → D.host.E)} (Q : Pl D.host.E) {y : Fin n → EAf D}
    (hy : y ∈ hat Λ) : InCmp (idem Q) Λ (idem Q • y) := ⟨smul_mem_hat (idem_mem Q) hy, by rw [smul_smul, idem_mul_self]⟩
end GlobalTheory.AdIsom.BaseVec
