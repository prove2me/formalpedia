-- Prove2me | solution 1 for P2M_Formalism_L2_KerInert_RepFrame_mAt_apply_cast__1156b677680e
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:29:12.264479+00:00
-- url     : https://prove2.me/submissions/1bf312b6-98ca-4916-b17c-e458e12ce766

import Definitions.hex_c1.hex_11.Def_Formalism_LocalToGlobal_InertKernelTheory_FrameLatMap
import Definitions.hex_fc.hex_19.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_LocalLevelIsKOneAtT
import Definitions.hex_86.hex_9c.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementJets
import Definitions.hex_d4.hex_df.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntBasis
import Definitions.hex_ee.hex_83.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_RepFrame

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.RepFrame
open Formalism.MainNotions.FormalGroupSystem Formalism.L2.Th1.D Formalism.L2.Th1.Top Formalism.L2.KerInert.K1
open Formalism.L2.G.Pend (k0ToC wittFractionAlgebraCp Frm invF zOfX tw mAt rank_eq mAt_mul Pi Qi)
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker
variable {p : ℕ} [Fact p.Prime] (X : Sys p) [IsFractionRing X.G.O X.G.Kf] (E : Formalism.L2.G.Pend.CEmbC X.G)
theorem solution (j : ℕ) (v : X.Pl) (s : Fin (X.G.P.n' v))
    (Q : Matrix (Fin ((X.Pj j).m + 1)) (Fin ((X.Pj j).m + 1)) (X.G.P.Qq v)) (a : Fin ((X.Pj j).m + 1))
    (y : Fin (NN X.G.P.m X.t j)) :
    (letI := wittFractionAlgebraCp p
     letI := Formalism.L2.G.Pend.algKfC E.toCEmb
     mAt X ℂ_[p] j v s Q y (Fin.cast (rank_eq X j) a)) = twE X E v s (Q (Fin.cast (rank_eq X j).symm y) a) := by
  simp [mAt, twE]
