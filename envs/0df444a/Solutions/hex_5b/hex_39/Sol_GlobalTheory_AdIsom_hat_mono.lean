-- Prove2me | solution 1 for GlobalTheory.AdIsom.hat_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:08:37.874567+00:00
-- url     : https://prove2.me/submissions/e4f30fdc-c1ea-4f74-b99e-38c76b9e22ce

import Mathlib
import Definitions.hex_a2.hex_37.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_FlatSpaceComponents
import Definitions.hex_68.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatSelfDualOfUnimod
import Definitions.hex_d7.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralChangeBaseFrameOrthonormal
import Definitions.hex_3a.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HalfPrincipalAndSplit
import Definitions.hex_01.hex_9b.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapSplit
import Definitions.hex_ff.hex_51.Def_Formalism_LocalToGlobal_Divisibility_DefGroupLemmas
import Definitions.hex_c1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemHatIffOfSelfDual
import Theorems.hex_98.hex_16.Thm_GlobalTheory_AdIsom_zero_mem_hat
import Theorems.hex_8d.hex_6a.Thm_GlobalTheory_AdIsom_add_mem_hat
import Theorems.hex_40.hex_e9.Thm_GlobalTheory_AdIsom_smul_mem_hat
import Theorems.hex_82.hex_67.Thm_GlobalTheory_AdIsom_inc_mem_hat
import Theorems.hex_a7.hex_66.Thm_GlobalTheory_AdIsom_hat_induction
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Lev Formalism.IndefR.Links
open Formalism.IndefR.Datum (IsSelfDualC)
open scoped TensorProduct nonZeroDivisors
open GlobalTheory GlobalTheory.AdIsom
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.FlatSpaceComponents
open GlobalTheory.StdFrames hiding OA
open GlobalTheory.IdemSupport (cP cO)
open GlobalTheory.NormSum.AdLattice (lat)
variable {D : D7}
variable {n : ℕ} {Λ : Submodule (𝓞 D.host.E) (Fin n → D.host.E)}
namespace GlobalTheory.AdIsom
theorem _root_.solution {Λ' : Submodule (𝓞 D.host.E) (Fin n → D.host.E)} (h : Λ ≤ Λ') : hat Λ ⊆ hat (D := D) Λ' :=
  fun _ hy => hat_induction (fun _ hx => inc_mem_hat (h hx)) zero_mem_hat (fun _ _ => add_mem_hat)
    (fun _ ha _ => smul_mem_hat ha) hy
end GlobalTheory.AdIsom
