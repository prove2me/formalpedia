-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.KerRat.period_true
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:13:42.301303+00:00
-- url     : https://prove2.me/submissions/8f766f37-5760-4ec1-b368-66ff07549245

import Mathlib
import Definitions.hex_a8.hex_04.Def_Formalism_LocalToGlobal_KernelLattices_ColInst
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_a6.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_JetsInIffStepField
import Definitions.hex_2f.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KernelAtPointPenultimateStepFirstCoupledKernel
import Definitions.hex_bc.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_YsAtFiniteNonempty
import Definitions.hex_b2.hex_14.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevQFiniteIndexAndRoot
import Definitions.hex_94.hex_84.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_XiEntryInvariant
import Definitions.hex_1e.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FirstCoupledKernelEquivariantCosets
import Definitions.hex_a3.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_KAtTopEquiv
import Definitions.hex_2e.hex_11.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_KmapOfOkOfVecP
import Definitions.hex_39.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ChThOkOfColIn
import Definitions.hex_fc.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KernelsOverOfFamily
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_c8.hex_1a.Thm_GlobalTheory_Mem_Base_wts_isOk
import Theorems.hex_a7.hex_36.Thm_GlobalTheory_Mem_Col2_KerRat_ptilCol_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms Formalism.L2.Ker GlobalTheory.Mem.Col2 GlobalTheory.TopStep GlobalTheory.GO
open GlobalTheory.LvT.Built (kAt)
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.KerRat
open GlobalTheory.Mem GlobalTheory.Mem.Chr Formalism.MainNotions
attribute [local instance] GlobalTheory.Mem.Col2.starE
variable {B : GlobalTheory.Mem.Base} {X : PreX B.toPre} (I : TC B X)
variable {I}
variable (I) (l : I.Laws)
variable {I} {u : B.Word} {a : I.ι}
namespace GlobalTheory.Mem.Col2.KerRat
theorem _root_.solution (h : I.Ok) (hR : ∀ i, i < B.R.m → ReadsAt B.fields.emb B.embLL (l.ch u a) (kTrue I u a) i)
    (hE : ∀ i, i < B.R.m → EqTarget B.fields.emb (kTrue I u a) i) {b : (I.idx a).β (B.R.m - 2 + 1)}
    (hY : YbHyp (Pr := B.primes X) (R := B.R) I.sel (I.tup a) (I.cst a) (I.idx a) u (B.R.m - 2) b)
    (hK : KerEquivC (Pr := B.primes X) B.wts I.Ch I.sel (I.tup a) (I.cst a) (I.idx a) I.A u (B.R.m - 2) b hY I.Ps)
    (hF : ∀ j, (chF (Pr := B.primes X) B.wts I.sel (I.tup a) (I.idx a) u j).Ok)
    (hM : (mtildeGSD (Pr := B.primes X) B.wts I.Ch I.sel (I.tup a) I.Ps).Ok) (φ : MfV (Pr := B.primes X) B.wts I.Ch u)
    (z : MtildeV (Pr := B.primes X) B.wts I.Ch I.sel (I.tup a) I.Ps) :
    (I.per l u a).PtilCol ((I.fm l u a).emb 0 (colForm I l h u a φ)) (rowForm I l h u a z) =
      B.embLL (PtilFF (Pr := B.primes X) B.wts I.Ch I.sel (I.tup a) I.Ps hM u
        (colMu (Pr := B.primes X) B.wts I.Ch I.sel (I.tup a) (I.cst a) (I.idx a) I.A u (B.R.m - 2) b hY I.Ps hK hF
          (h.idx_ok a) φ).1 z.1) :=
  ptilCol_eq (Pr := B.primes X) B.wts I.Ch I.A (reps I u a) (I.chIn u a).rho (I.chIn u a).rho' (I.chIn u a).jet (I.chIn u a).DG
    (l.ch u a) hK hF (h.idx_ok a) φ (base_fields_primes_ok B X).1 l.pr B.wts_isOk h.sel_ok (tilOk I h u a) B.embLL hR hE
    (I.perIn u a).b0 (I.perIn u a).ext (I.perIn u a).H (l.per u a) hM z
end GlobalTheory.Mem.Col2.KerRat
