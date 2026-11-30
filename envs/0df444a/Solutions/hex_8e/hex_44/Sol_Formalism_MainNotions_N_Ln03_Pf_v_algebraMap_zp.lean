-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln03.Pf.v_algebraMap_zp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:25:32.473758+00:00
-- url     : https://prove2.me/submissions/25159bfd-c280-40fb-b334-15b544592296

import Definitions.hex_7f.hex_94.Def_Formalism_SharpRestriction_LevelLetterCocycles_TeichOnto
import Definitions.hex_ad.hex_24.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfUTieRec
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
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln03 Formalism.MainNotions.N.Ln03.Pf
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br Module IsLocalRing Formalism.MainNotions.N.Ln03
variable {l : ℕ} [Fact l.Prime]
namespace Formalism.MainNotions.N.Ln03.Pf
theorem _root_.solution (P : LocPrime l) (LL : FinExt l) (y : ℤ_[l]) (hy : y ≠ 0) :
    P.v LL (algebraMap ℤ_[l] ↥LL.1 y) = ((y.valuation : ℕ) : WithTop ℚ) := by
  have hint : ∀ z : ℤ_[l], 0 ≤ P.v LL (algebraMap ℤ_[l] ↥LL.1 z) := fun z =>
    (P.v_O LL _).2 (Subalgebra.algebraMap_mem (OL LL) z)
  have spec := PadicInt.unitCoeff_spec hy
  set w := PadicInt.unitCoeff hy
  have hw : P.v LL (algebraMap ℤ_[l] ↥LL.1 (w : ℤ_[l])) = 0 := by
    have h1 := hint (w : ℤ_[l])
    have h2 := hint ((w⁻¹ : ℤ_[l]ˣ) : ℤ_[l])
    have hsum : P.v LL (algebraMap ℤ_[l] ↥LL.1 (w : ℤ_[l])) +
        P.v LL (algebraMap ℤ_[l] ↥LL.1 ((w⁻¹ : ℤ_[l]ˣ) : ℤ_[l])) = 0 := by
      rw [← AddValuation.map_mul, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one,
        AddValuation.map_one]
    exact le_antisymm ((le_add_of_nonneg_right h2).trans hsum.le) h1
  conv_lhs => rw [spec]
  rw [map_mul, map_pow, map_natCast, AddValuation.map_mul, AddValuation.map_pow, hw, P.v_l, zero_add,
    nsmul_one]
end Formalism.MainNotions.N.Ln03.Pf
