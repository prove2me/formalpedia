-- Prove2me | solution 1 for GlobalTheory.ExtGood.aeval_mul_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T11:33:53.685039+00:00
-- url     : https://prove2.me/submissions/326430a2-7261-41ea-9fb7-488c5eca0a29

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_10.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotentialPhiSub
import Definitions.hex_d3.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteClassesSubsetAdmissibleOfGoodO
import Definitions.hex_9f.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCrystallineIffMemH1f
import Definitions.hex_26.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAdaptedOfSurjective
import Definitions.hex_d2.hex_86.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineOfExtensionLatticeStatement
import Definitions.hex_43.hex_12.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameTypeOfExtensionLatticeStatement
import Definitions.hex_d6.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineExtensionOfJumpsStatement
import Definitions.hex_75.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExtensionLatticeIsCrysTameTypeWithJumps
import Theorems.hex_83.hex_44.Thm_GlobalTheory_Per_ExactMult_map_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.ExtGood
variable {l : ℕ} [Fact l.Prime] {a e : ℕ} [NeZero a] [NeZero e] (ϖ : PiSys l e) {LL : FinExt l}
  [HasUnr a LL] [TameDescentExponentData ↥LL.1 l e a] (Pl : LocPrime l)
namespace GlobalTheory.ExtGood
theorem _root_.solution {K M : Type*} [Field K] [AddCommGroup M] [Module K M] (A : Module.End K M)
    (p q : Polynomial K) (x : M) (h : Polynomial.aeval A q x = 0) : Polynomial.aeval A (p * q) x = 0 := by
  rw [map_mul, Module.End.mul_apply, h, map_zero]
end GlobalTheory.ExtGood
