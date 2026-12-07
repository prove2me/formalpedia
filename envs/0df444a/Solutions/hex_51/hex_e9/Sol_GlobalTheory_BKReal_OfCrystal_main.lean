-- Prove2me | solution 1 for GlobalTheory.BKReal.OfCrystal.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T11:30:14.683038+00:00
-- url     : https://prove2.me/submissions/0e143272-ade7-4792-a1b5-400a7db748ec

import Mathlib
import Definitions.hex_cc.hex_78.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsIterateDerivative
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_68.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrismaticFCrystalValueLocalPrismAinfWittTensor
import Definitions.hex_80.hex_98.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FreeOfXRegularQuotientTorsionFreeScalarTower
import Definitions.hex_aa.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBreuilKisinModuleBasisOfFCrystal
import Theorems.hex_20.hex_25.Thm_GlobalTheory_BKReal_OfCrystal_nonempty_bkMod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.Per PowerSeries
open GlobalTheory GlobalTheory.BKReal GlobalTheory.BKReal.OfCrystal
variable {l : ℕ} [hl : Fact l.Prime] {a : ℕ} [NeZero a] {e : ℕ} [NeZero e]
  {O : Type} (K : Type) [CommRing O] [Algebra ℤ_[l] O] [Module.Free ℤ_[l] O] [Module.Finite ℤ_[l] O]
  [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K] [NormedAlgebra ℚ_[l] K]
  (t : Wq l a →ₐ[ℤ_[l]] O) (ϖ : PiSys l e)
variable {K}
namespace GlobalTheory.BKReal.OfCrystal
theorem _root_.solution : GlobalTheory.Published.BhattScholzeCrystallineLattices → ∀ (l : ℕ) [Fact l.Prime] (a e : ℕ) [NeZero a] [NeZero e] (O K : Type) [CommRing O] [Algebra ℤ_[l] O] [Module.Free ℤ_[l] O] [Module.Finite ℤ_[l] O] [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K] [NormedAlgebra ℚ_[l] K] (t : Wq l a →ₐ[ℤ_[l]] O) (ϖ : PiSys l e) (T : Lat a O K ϖ), (letI := zlLat T; ∃ E : FCrys l ↥(OL (ϖ.field a)), IsRealisation (ϖ.field a) E ↥T.L.T (actZ T)) → Nonempty (BKMod t ϖ T) :=
  fun BS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ t ϖ T h => nonempty_bkMod t ϖ BS T h
end GlobalTheory.BKReal.OfCrystal
