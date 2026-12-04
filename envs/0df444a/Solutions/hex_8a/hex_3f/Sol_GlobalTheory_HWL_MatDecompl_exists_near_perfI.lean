-- Prove2me | solution 1 for GlobalTheory.HWL.MatDecompl.exists_near_perfI
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T18:49:03.285113+00:00
-- url     : https://prove2.me/submissions/0e2835d2-0773-4524-93a9-87cb117ddad0

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_ee.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SeriesOfPrecomplete
import Definitions.hex_ce.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltWittEqZeroOfPrimeMulEqZero
import Definitions.hex_ff.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachInclusionInjectiveSaturatedInter
import Definitions.hex_7a.hex_04.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisFixedTensorWittCompletePiAdicModEll
import Definitions.hex_d6.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisFixedSubringTensorWittSaturatedComplete
import Definitions.hex_cf.hex_44.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EtalePhiMatrixDecompletionToWach
import Theorems.hex_e4.hex_94.Thm_GlobalTheory_HWL_MatDecompl_chi_eq_one
import Theorems.hex_6c.hex_33.Thm_GlobalTheory_HWL_MatDecompl_fixH_pi
import Theorems.hex_66.hex_b4.Thm_GlobalTheory_FrobDescent_Hinf_le_GK
import Theorems.hex_43.hex_ea.Thm_GlobalTheory_FrobDescent_exists_near
import Theorems.hex_2b.hex_d1.Thm_GlobalTheory_FrobDescent_frob_iter_teich
import Theorems.hex_9a.hex_4d.Thm_GlobalTheory_FrobDescent_lift_closure
import Theorems.hex_f5.hex_c4.Thm_GlobalTheory_FrobDescent_piR_add_one_pow
import Theorems.hex_08.hex_15.Thm_GlobalTheory_HWL_MatDecompl_Conj_trans
import Theorems.hex_d4.hex_a3.Thm_GlobalTheory_HWL_MatDecompl_algebraMap_mem_perfI
import Theorems.hex_40.hex_c3.Thm_GlobalTheory_HWL_MatDecompl_exists_inv_perfI
import Theorems.hex_a3.hex_c6.Thm_GlobalTheory_HWL_MatDecompl_mem_perfI_of_io
import Theorems.hex_ae.hex_ca.Thm_GlobalTheory_HWL_MatDecompl_mem_perfI_of_iterate
import Theorems.hex_fb.hex_5b.Thm_GlobalTheory_TorsionBoundCompare_tmul_iter
import Theorems.hex_84.hex_3f.Thm_P2M_GlobalTheory_FrobDescent__root_pow_acb1d9ad208b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL GlobalTheory.Decompl GlobalTheory.FrobDescent
noncomputable section
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.MatDecompl
open GlobalTheory.Cyc
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} {AI : LocAinf l P} {K : FinExt l} {s : ℕ}
  {LL : FinExt l} {Γ : GamS P K s LL} {R : WSer Γ}
set_option synthInstance.maxHeartbeats 400000
namespace GlobalTheory.HWL.MatDecompl
theorem _root_.solution (h : Good K s LL) (I : IoS AI R) (hI : IoW I) (x : RW LL)
    (hx : FixH AI K x) (m : ℕ) : ∃ u ∈ perfI I l, NearPi AI LL s m (x - u) := by
  obtain ⟨u, hu, hu'⟩ := exists_inv_perfI I l
  refine exists_near AI K LL s _ (algebraMap_mem_perfI I l) u hu hu' (lift_closure _ _ ?_)
    (fun g hg => fixH_pi I g (Hinf_le_GK h hg) (chi_eq_one P h hg))
    x (fun g hg => hx g (Hinf_le_GK h hg) (chi_eq_one P h hg)) m
  rintro y (⟨j, rfl⟩ | ⟨z, hz, k, hk, hl, hzk, hy⟩)
  · refine mem_perfI_of_iterate I l j (l ^ s) _ ?_
    refine (GlobalTheory.TorsionBoundCompare.tmul_iter LL j _).trans ?_
    rw [frob_iter_teich, εroot_pow]
    exact piR_add_one_pow AI LL s
  · have hint : ∀ i, Γ.emb i ⟨z, hz⟩ ∈ OL LL := fun i => by
      refine IsIntegral.of_pow hk ?_
      have : (⟨z, hz⟩ : ↥(K0 K)) ^ k = 1 := Subtype.ext hzk
      rw [← map_pow, this, map_one]
      exact isIntegral_one
    exact mem_perfI_of_io I l (hI ⟨z, hz⟩ k hk hl hzk y hy (fun i => ⟨_, hint i⟩) fun _ => rfl)
end GlobalTheory.HWL.MatDecompl
