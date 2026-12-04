-- Prove2me | solution 1 for GlobalTheory.XiQuotient.quotient_complete
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T10:31:43.470714+00:00
-- url     : https://prove2.me/submissions/560ab2a3-b7ee-4de8-beb1-1bcf7e599e5e

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_33.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TensorQuotientTorsionFreeComplete
import Theorems.hex_fe.hex_72.Thm_GlobalTheory_XiQuotient_isAdicComplete_coker
import Theorems.hex_00.hex_cd.Thm_GlobalTheory_XiQuotient_smul_l
import Theorems.hex_0e.hex_e6.Thm_GlobalTheory_XiQuotient_ainf_complete
import Theorems.hex_20.hex_01.Thm_GlobalTheory_XiQuotient_inclW_injective
import Theorems.hex_a0.hex_95.Thm_GlobalTheory_XiQuotient_xi_pow_regular
import Theorems.hex_58.hex_65.Thm_GlobalTheory_XiQuotient_toMxi_val
import Theorems.hex_dc.hex_2e.Thm_GlobalTheory_XiQuotient_toMxi_surjective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation
noncomputable section
open GlobalTheory GlobalTheory.XiQuotient
variable {l : ℕ} [Fact l.Prime]
variable {P : LocPrime l} (AI : LocAinf l P)
namespace GlobalTheory.XiQuotient
theorem _root_.solution (a b : ℤ) (hab : a ≤ b) :
    (∀ q : Qab (AinfSub l) (xiU AI) a b, (l : ℤ_[l]) • q = 0 → q = 0) ∧
      IsAdicComplete (Ideal.span {(l : ℤ_[l])}) (Qab (AinfSub l) (xiU AI) a b) := by
  obtain ⟨k, rfl⟩ := Int.exists_add_of_le hab
  have hk : ∀ y : Ainf l, ((xiU AI ^ (a + k) : (WCb l)ˣ) : WCb l) * inclW l y =
      ((xiU AI ^ a : (WCb l)ˣ) : WCb l) * inclW l (AI.ξ ^ k * y) := by
    intro y
    rw [zpow_add, Units.val_mul, zpow_natCast, Units.val_pow_eq_pow_val, map_mul, map_pow, mul_assoc]
    rfl
  refine isAdicComplete_coker (l : ℤ_[l]) ainf_complete ?_ (LinearMap.mulLeft ℤ_[l] (AI.ξ ^ k))
    ((Submodule.mkQ _) ∘ₗ toMxi AI a)
    ((Submodule.mkQ_surjective _).comp (toMxi_surjective AI a)) ?_ (xi_pow_regular AI k)
  · intro x hx
    rw [smul_l, mul_comm] at hx
    exact WittVector.eq_zero_of_p_mul_eq_zero x hx
  · intro x
    rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      Submodule.mem_comap, Submodule.subtype_apply, toMxi_val]
    constructor
    · rintro ⟨_, ⟨y, rfl⟩, hy⟩
      refine ⟨y, inclW_injective ?_⟩
      have hy' : ((xiU AI ^ (a + k) : (WCb l)ˣ) : WCb l) * inclW l y =
          ((xiU AI ^ a : (WCb l)ˣ) : WCb l) * inclW l x := hy
      rw [hk] at hy'
      exact (Units.mul_right_inj _).1 hy'
    · rintro ⟨y, rfl⟩
      exact ⟨inclW l y, ⟨y, rfl⟩, hk y⟩
end GlobalTheory.XiQuotient
