-- Prove2me | solution 1 for GlobalTheory.BKIntDescent.HfD_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T02:51:06.130826+00:00
-- url     : https://prove2.me/submissions/70d6e104-4227-4ede-9fda-2c8f730ce750

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_43.hex_ff.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__RationalDualityOfAllCoefficients_8c9efc4f333ec483
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_bc.hex_99.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntegralDualFunctionalStatement
import Definitions.hex_7c.hex_73.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoboundaryModIffForallTraceFormCoboundaryStatement
import Definitions.hex_88.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZlLatticeOfCoefficientLatticeStatement
import Definitions.hex_8c.hex_99.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DualLatticeRestrictScalarsTraceFormStatement
import Definitions.hex_46.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlochKatoAnnihilatorOfIntegralLocalDuality
import Theorems.hex_90.hex_2a.Thm_GlobalTheory_BKIntDescent_mem_finiteCocycles_restrictScalars_Ql
import Theorems.hex_31.hex_8f.Thm_GlobalTheory_BKIntDescent_mem_HfD_iff
import Theorems.hex_a9.hex_a3.Thm_GlobalTheory_BKIntDescent_mem_HfD_iffZ
import Theorems.hex_80.hex_fb.Thm_CrisAway_Bridge_CrisLoc_CrisAwayLemmas_exists_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
noncomputable section
open GlobalTheory GlobalTheory.BKIntDescent
variable {l : ℕ} [Fact l.Prime]
variable {K : FinExt l}
variable {LL O V : Type} [Field LL] [Algebra ℚ_[l] LL] [CommRing O] [Algebra O LL]
  [AddCommGroup V] [Module LL V] [Module ℚ_[l] V] [IsScalarTower ℚ_[l] LL V] [Module O V]
  [IsScalarTower O LL V] [Module ℤ_[l] V] [IsScalarTower ℤ_[l] ℚ_[l] V] {ρ : Representation LL ↥(GK K) V}
variable [TopologicalSpace V] [ContinuousAdd V] [ContinuousConstSMul LL V] [ContinuousConstSMul ℚ_[l] V]
namespace GlobalTheory.BKIntDescent
theorem _root_.solution (P : LocPrime l) (L : Lattice (O := O) ρ) (LZ : Lattice (O := ℤ_[l]) (GlobalTheory.PstCoeff.resQ ρ))
    (q : (V ⧸ L.T) ≃+ (V ⧸ LZ.T)) (hq : ∀ v, q (Submodule.Quotient.mk v) = Submodule.Quotient.mk v)
    (c : ↥(GK K) → V ⧸ L.T) : c ∈ HfD (P.PD K) L ↔ (fun g => q (c g)) ∈ HfD (P.PD K) LZ := by
  rw [mem_HfD_iff, mem_HfD_iffZ]
  refine exists_congr fun z => and_congr (mem_finiteCocycles_restrictScalars_Ql P ρ z).symm
    (exists_congr fun v => forall_congr' fun g => ?_)
  rw [← hq, q.injective.eq_iff]
end GlobalTheory.BKIntDescent
