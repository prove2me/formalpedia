-- Prove2me | solution 1 for GlobalTheory.HeightCounting.Up.GoodPrimeSelection.avD_heq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T10:43:38.677091+00:00
-- url     : https://prove2.me/submissions/4a51f47a-c3f7-4200-b356-51f48c4228d5

import Definitions.hex_6b.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnlocalizedSaturatedState
import Definitions.hex_59.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DsExistsOfDiscreteSeriesExists_0140fb83f6ff0c4c
import Definitions.hex_f0.hex_80.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GoodTwistOfSeedCharacterPowers
import Theorems.hex_31.hex_0c.Thm_GlobalTheory_HeightCounting_Up_GoodPrimeSelection_auxiliaryPrime_eq_of_same_ranks_host
import Theorems.hex_67.hex_7a.Thm_GlobalTheory_HeightCounting_Up_GoodPrimeSelection_discr_eq
import Theorems.hex_c6.hex_63.Thm_GlobalTheory_HeightCounting_Up_GoodPrimeSelection_mem_avD_iff
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_bb.hex_6d.Thm_GlobalTheory_Fc_Link_host
import Theorems.hex_c7.hex_0b.Thm_GlobalTheory_LatticeAreaBound_discr_eq
import Theorems.hex_9b.hex_5e.Thm_GlobalTheory_NormSum_Denom_InCodiff_gal
import Theorems.hex_51.hex_cf.Thm_GlobalTheory_QuadraticZeta_discr_eq
import Theorems.hex_10.hex_d7.Thm_GlobalTheory_Svd_StdTie_intro
import Theorems.hex_4c.hex_c2.Thm_GlobalTheory_TwistChoice_heq_places
import Theorems.hex_b8.hex_5b.Thm_GlobalTheory_TwistChoice_same_basic
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up GlobalTheory.TwistChoice
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up GlobalTheory.HeightCounting.Up.GoodPrimeSelection
namespace GlobalTheory.HeightCounting.Up.GoodPrimeSelection
theorem _root_.solution {D D' : D7} (h : SameExport D D') {i : D.ntw.Tw} {i' : D'.ntw.Tw} (hi : HEq i i') :
    HEq (avD D (avDesign D) i) (avD D' (avDesign D') i') := by
  have hl : D.ntw.l i = D'.ntw.l i' := ((same_basic h.gal h.set h.frm).2.2.2.2 i i' hi).1
  have hd : avPrimesDesign D i = avPrimesDesign D' i' := by
    unfold avPrimesDesign
    rw [hl, auxiliaryPrime_eq_of_same_ranks_host h.gal.R h.gal.host, discr_eq h.gal.R h.gal.host]
  refine heq_places h.gal.R h.gal.host (s := avPrimes D ∪ avPrimesDesign D i) (mem_avD_iff i) ?_
  intro v
  rw [mem_avD_iff i' v, h.av, hd]
end GlobalTheory.HeightCounting.Up.GoodPrimeSelection
