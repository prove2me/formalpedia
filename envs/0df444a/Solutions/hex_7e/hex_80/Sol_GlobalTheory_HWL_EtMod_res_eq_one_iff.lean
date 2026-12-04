-- Prove2me | solution 1 for GlobalTheory.HWL.EtMod.res_eq_one_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:17:20.915144+00:00
-- url     : https://prove2.me/submissions/8c46bae5-2311-4c18-961a-47819e777ae6

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_91.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachInclusionInjectiveSaturatedInterStatement
import Definitions.hex_ea.hex_56.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FixedByCyclotomicKernelEtalePhiSolutionMemWachStatement
import Definitions.hex_d7.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ResEqOneIff
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.EtMod
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.HWL.EtMod
theorem _root_.solution {P : LocPrime l} {K : FinExt l} {s : ℕ} {LL : FinExt l} (Γ : GamS P K s LL)
    (g : ↥(GK K)) : Γ.resΓ g = 1 ↔ P.χQ (g : GQ l) = 1 := by
  have h : algebraMap ↥(OL LL) ↥LL.1 (Γ.χΓ (Γ.resΓ g) : ↥(OL LL)) =
      algebraMap ℚ_[l] ↥LL.1 (P.χQ (g : GQ l) : ℚ_[l]) := by
    rw [Γ.χΓ_res g, P.PD_χ]
  constructor
  · intro hg
    rw [hg, map_one, Units.val_one, map_one] at h
    apply Units.ext
    apply (algebraMap ℚ_[l] ↥LL.1).injective
    rw [← h, Units.val_one, map_one]
  · intro hg
    rw [hg, Units.val_one, map_one] at h
    apply Γ.χΓ_inj
    rw [map_one]
    apply Units.ext
    exact Subtype.ext h
end GlobalTheory.HWL.EtMod
