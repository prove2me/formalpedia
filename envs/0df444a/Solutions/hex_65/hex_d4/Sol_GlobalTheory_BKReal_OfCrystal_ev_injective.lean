-- Prove2me | solution 1 for GlobalTheory.BKReal.OfCrystal.ev_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T11:18:00.51352+00:00
-- url     : https://prove2.me/submissions/8b7e56af-c321-4b13-a528-2387bd950e41

import Mathlib
import Definitions.hex_cc.hex_78.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsIterateDerivative
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_68.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrismaticFCrystalValueLocalPrismAinfWittTensor
import Definitions.hex_80.hex_98.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FreeOfXRegularQuotientTorsionFreeScalarTower
import Definitions.hex_aa.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBreuilKisinModuleBasisOfFCrystal
import Theorems.hex_da.hex_2e.Thm_GlobalTheory_BKReal_OfCrystal_iR_toAc
import Theorems.hex_59.hex_f4.Thm_GlobalTheory_BKReal_OfCrystal_iR_injective
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_d0.hex_a2.Thm_GlobalTheory_BKReal_coeff_toAc
import Theorems.hex_6c.hex_57.Thm_GlobalTheory_BKReal_emb_zero
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp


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
theorem _root_.solution (t : Wq l a →ₐ[ℤ_[l]] O) (K : Type) [NormedField K] [IsUltrametricDist K] [Algebra O K]
    [IsUnitBall O K] [NormedAlgebra ℚ_[l] K] : Function.Injective ((inclW l).comp (ϖ.ev a)) := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[l] K).injective
  refine (injective_iff_map_eq_zero _).2 fun s hs => PowerSeries.ext fun n => ?_
  have h1 : toAc t K s = 0 := iR_injective K t ϖ (by
    rw [iR_toAc, map_zero, show inclW l (ϖ.ev a s) = 0 from hs, tmul_zero])
  have h2 := coeff_toAc t K s 0 n
  rw [h1, emb_zero] at h2
  by_contra h0
  obtain ⟨m, u, hu⟩ := WittVector.exists_eq_pow_p_mul' _ h0
  rw [hu, map_mul, map_mul, map_pow, map_pow, map_natCast, map_natCast] at h2
  exact mul_ne_zero (pow_ne_zero m (Nat.cast_ne_zero.2 hl.out.ne_zero))
    ((u.isUnit.map t).map (algebraMap O K)).ne_zero h2.symm
end GlobalTheory.BKReal.OfCrystal
