-- Prove2me | solution 1 for GlobalTheory.HWL.Rational.approx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T20:19:09.933301+00:00
-- url     : https://prove2.me/submissions/3fdc9627-89c0-4eaf-ad63-5aa269961a97

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_6f.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PadicClosed
import Definitions.hex_41.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodOfComplete
import Definitions.hex_ce.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltWittEqZeroOfPrimeMulEqZero
import Definitions.hex_37.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegersCompleteDVR
import Definitions.hex_d7.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CocycleTwistCoboundaryOnBall
import Definitions.hex_d2.hex_52.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NearPiSepComplete
import Definitions.hex_ff.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachInclusionInjectiveSaturatedInter
import Definitions.hex_d6.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisFixedSubringTensorWittSaturatedComplete
import Definitions.hex_7a.hex_04.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisFixedTensorWittCompletePiAdicModEll
import Definitions.hex_84.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusConstantsPiAdicFiltrationModEll
import Definitions.hex_47.hex_82.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltInvariantApproxByEpsilonRootsClosure
import Definitions.hex_74.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FixedByCyclotomicKernelEtalePhiSolutionMemWach
import Theorems.hex_9e.hex_fc.Thm_GlobalTheory_HWL_Rational_exists_inv
import Theorems.hex_3e.hex_3a.Thm_GlobalTheory_HWL_Rational_approx_subring
import Theorems.hex_e1.hex_0c.Thm_GlobalTheory_HWL_Rational_tilt_mem
import Theorems.hex_46.hex_f4.Thm_GlobalTheory_HWL_Rational_eroot_mem
import Theorems.hex_d8.hex_cd.Thm_GlobalTheory_HWL_Rational_mem_perf
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL GlobalTheory.Decompl GlobalTheory.Cyc
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.Rational
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} {AI : LocAinf l P} {K : FinExt l} {s : ℕ}
  {LL : FinExt l}
variable {Γ : GamS P K s LL} {R : WSer Γ}
set_option maxHeartbeats 1000000
namespace GlobalTheory.HWL.Rational
theorem _root_.solution (hG : Good K s LL) (I : IoS AI R) (hW : IoW I) (y : RW LL) (hy : FixH AI K y) (m : ℕ) :
    ∃ (n : ℕ) (y0 : RW LL) (e : R.EE) (r : RW LL),
      (φRW LL)^[n] y0 = I.ioE e + (l : RW LL) * r ∧ NearPi AI LL s m (y - y0) := by
  obtain ⟨t, ht⟩ := exists_inv I
  obtain ⟨y0, ⟨n, e, r, h1⟩, h2⟩ := approx_subring hG
    (perf (I.ioE : R.EE →+* RW LL) (φRW LL : RW LL →+* RW LL) (fun e => ⟨_, (I.ioE_φ e).symm⟩) l)
    (fun o => mem_perf 0 1 (algebraMap ↥(OL LL) R.EE o) ((I.ioE.commutes o).symm.trans (pow_one _).symm))
    (I.ioE t) (mem_perf 0 1 t (pow_one _).symm) ht
    (by
      rintro x (⟨j, rfl⟩ | ⟨c, hc, m, hm, hl, hcm, hx⟩)
      · obtain ⟨e, he⟩ := eroot_mem I j
        exact mem_perf j (l ^ s) e he
      · obtain ⟨e, he⟩ := tilt_mem I hW c hc m hm hl hcm x hx
        exact mem_perf 0 1 e (he.symm.trans (pow_one _).symm)) y hy m
  exact ⟨n, y0, e, r, h1, h2⟩
end GlobalTheory.HWL.Rational
