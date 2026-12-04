-- Prove2me | solution 1 for GlobalTheory.NL.IoXQ.io_Q
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T12:50:40.719529+00:00
-- url     : https://prove2.me/submissions/37029bbc-0359-4f48-a55c-21eaefd614e7

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_ff.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachInclusionInjectiveSaturatedInter
import Definitions.hex_33.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachInclusionXQFrobenius
import Theorems.hex_3c.hex_7b.Thm_GlobalTheory_NL_IoXQ_io_Q_gen
import Theorems.hex_88.hex_50.Thm_GlobalTheory_NL_IoXQ_tmul_Q
import Theorems.hex_15.hex_9d.Thm_GlobalTheory_NL_IoXQ_teich_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.IoXQ
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL PowerSeries
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} {AI : LocAinf l P} {K : FinExt l} {LL : FinExt l}
  {W : LocWach (P.PD K) ↥LL.1 ↥(OL LL) (P.v LL) (Module.finrank ℚ_[l] ↥(K0 K))} {s : ℕ}
  (E : EtTie W (RA LL) (RW LL) (inclR LL) (φRW LL) (fun g : ↥(GK K) => AI.gRW LL (g : GQ l))
    ((1 : ↥(OL LL)) ⊗ₜ[ℤ_[l]] (WittVector.teichmuller l (AI.εroot s) - 1)))
namespace GlobalTheory.NL.IoXQ
theorem _root_.solution (hs : W.s = s) : E.io W.Q = (1 : ↥(OL LL)) ⊗ₜ[ℤ_[l]] AI.ξ :=
  ((io_Q_gen E).trans (tmul_Q _ _ _ _ (teich_pow hs))).trans
    (congrArg (fun p => (1 : ↥(OL LL)) ⊗ₜ[ℤ_[l]] ∑ i ∈ Finset.range p, (WittVector.teichmuller l AI.ε1) ^ i)
      (P.PD_p K))
end GlobalTheory.NL.IoXQ
