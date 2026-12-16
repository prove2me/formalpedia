-- Prove2me | solution 1 for Formalism.L2.KerInert.SecondKernelHermitian.chain_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T11:14:44.79597+00:00
-- url     : https://prove2.me/submissions/1bc8a00f-8dea-4403-9367-dad9c062e443

import Definitions.hex_f6.hex_93.Def_Formalism_LocalToGlobal_InertKernelTheory_SubBSplit
import Definitions.hex_13.hex_a5.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_QuadraticBaseChangeGL3
import Definitions.hex_fc.hex_19.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_LocalLevelIsKOneAtT
import Definitions.hex_1a.hex_3d.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_K2Hermitian
import Theorems.hex_43.hex_2c.Thm_Formalism_L2_KerInert_SecondKernelHermitian_chain_linear
import Theorems.hex_4e.hex_02.Thm_Formalism_L2_KerInert_SecondKernelHermitian_trSub_mul
import Theorems.hex_0d.hex_80.Thm_Formalism_L2_KerInert_SecondKernelHermitian_blockDiag_mul
import Theorems.hex_17.hex_09.Thm_Formalism_L2_KerInert_SecondKernelHermitian_pairD_lin
import Theorems.hex_a6.hex_af.Thm_Formalism_L2_KerInert_SecondKernelHermitian_blockDiag_LkB
import Theorems.hex_5b.hex_7a.Thm_Formalism_L2_KerInert_SecondKernelHermitian_linSub_LkB
import Theorems.hex_c1.hex_9d.Thm_Formalism_L2_G_Pend_delEquivH
import Theorems.hex_35.hex_41.Thm_Formalism_L2_G_Pend_delF_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.SecondKernelHermitian
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.KerInert.K2 Formalism.L2.KerInert.SecondKernelInstances Formalism.L2.KerInert.SecondKernelDifference Formalism.L2.KerInert.SecondKernelSeries
  Formalism.L2.KerInert.QuadraticBaseChangeGL3
open Formalism.L2.G.Pend
variable {p : ℕ} [Fact p.Prime] (X : Sys p) (Kc : Type) [Field Kc] [Algebra X.G.Kf Kc] (j : ℕ)
namespace Formalism.L2.KerInert.SecondKernelHermitian
theorem _root_.solution [Algebra (Formalism.L2.G.Pend.K0 p) Kc] (V : X.ZA j → X.ZA j → Kc) (hV : BlockDiag X Kc j V)
    (A : ∀ v : Fin (X.Pj j).nV, GL (Fin ((X.Pj j).m + 1)) ((X.Pj j).Qq v))
    (Gm : (X.Pj j).Xsp) (hG : GoodG X Kc j Gm) (hO : OddDeg X j Gm)
    (τ : XspC (X.Pj (j + 1)) Kc →ₗ[Kc] XspC (X.Pj (j + 1)) Kc)
    (hτ : ∀ n, MvPolynomial.coeff n (trSub X Kc j V (polDel X Kc j Gm)) = τ (MvPolynomial.coeff n (polDel X Kc j Gm)))
    (g : MvPowerSeries (X.ZA j) Kc) :
    pairD X Kc j (polDel X Kc j ((X.Pj j).natAct A Gm))
        (linSub (fun z y => ∑ x, V z x * LkB X Kc j (glAt X j A) x y) g) =
      cA X Kc j (glAt X j A) • τ (pairD X Kc j (polDel X Kc j Gm) g) := by
  rw [chain_linear p X Kc j _ (blockDiag_mul X Kc j hV (blockDiag_LkB X Kc j _)), ← trSub_mul,
    ← chain_linear p X Kc j V hV, ← chain_linear p X Kc j _ (blockDiag_LkB X Kc j _), linSub_LkB,
    ← delF_apply, (delEquivH X Kc j A Gm _ hG hO).2, delF_apply, chain_linear p X Kc j V hV, pairD_lin X Kc j τ _ _ hτ]
end Formalism.L2.KerInert.SecondKernelHermitian
