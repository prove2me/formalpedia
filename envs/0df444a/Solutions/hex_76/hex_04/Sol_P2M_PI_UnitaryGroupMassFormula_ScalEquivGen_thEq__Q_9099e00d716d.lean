-- Prove2me | solution 1 for P2M_PI_UnitaryGroupMassFormula_ScalEquivGen_thEq__Q_9099e00d716d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:09:43.169168+00:00
-- url     : https://prove2.me/submissions/3866c671-ac88-47d0-9e4d-e1bbd066235f

import Mathlib
import Definitions.hex_d8.hex_29.Def_Formalism_PeriodIntegrals_ScalPairs
import Definitions.hex_aa.hex_aa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_GramNondeg
import Definitions.hex_f8.hex_02.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ScalarEquivalenceGeneral_ScalarFactorEqOneOfLe
import Theorems.hex_33.hex_ca.Thm_PI_UnitaryGroupMassFormula_ScalEquivGen_finrankHpQ
import Theorems.hex_95.hex_a9.Thm_PI_UnitaryGroupMassFormula_ScalEquivGen_memThPairsQ
import Theorems.hex_92.hex_86.Thm_P2M_PI_UnitaryGroupMassFormula_ScalEquivGen_thLe__Q_5a60f561c12f
import Theorems.hex_41.hex_3a.Thm_PI_UnitaryGroupMassFormula_ScalEquivGen_thEqQ
import Theorems.hex_6c.hex_ab.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_Xsp_le_UUE


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.ScalEquivGen
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E}
variable {Λ : Submodule (𝓞 E) S.V} {r k : ℕ} {T T' : E} {F : LFlag S r T}
  {F' F'' F''' : LFlag S r T'} {β γ : S.V ≃ₗ[E] S.V}
namespace PI.UnitaryGroupMassFormula.ScalEquivGen
theorem _root_.solution (hΛ : Submodule.IsLattice E Λ) (hdim : finrank E S.V = k + 2 * r + 1)
    (n' : ND Λ F F') (n'' : ND Λ F F'') (hs : s0 Λ F F' F'' β k = 1) :
    Th'' Λ F F' F'' β = Hp Λ F F'' := by
  have hTh := thEqQ hdim n' hs
  have hfst : Function.Injective
      ((LinearMap.fst E S.V S.V).comp (ThPairs Λ F F' F'' β).subtype) := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    rintro ⟨p, hp⟩ h0
    change p.1 = 0 at h0
    rw [memThPairsQ] at hp
    have h2 : p.2 ∈ UUE Λ F F'' ⊓ orth S (UUE Λ F F'') := by
      refine Submodule.mem_inf.mpr ⟨PI.UnitaryGroupMassFormula.BetaLUniq.Xsp_le_UUE S Λ hΛ F F'' ?_, hp.1.1.2⟩
      have h3 := (Xsp F).neg_mem hp.1.2
      rwa [h0, zero_sub, neg_neg] at h3
    rw [n''.2, Submodule.mem_bot] at h2
    exact Subtype.ext (Prod.ext h0 h2)
  have hsnd : Function.Injective
      ((LinearMap.snd E S.V S.V).comp (ThPairs Λ F F' F'' β).subtype) := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    rintro ⟨p, hp⟩ h0
    change p.2 = 0 at h0
    rw [memThPairsQ] at hp
    have h1 : p.1 ∈ UUE Λ F F' ⊓ orth S (UUE Λ F F') := by
      refine Submodule.mem_inf.mpr ⟨PI.UnitaryGroupMassFormula.BetaLUniq.Xsp_le_UUE S Λ hΛ F F' ?_, hp.1.1.1⟩
      have h3 := hp.1.2
      rwa [h0, sub_zero] at h3
    rw [n'.2, Submodule.mem_bot] at h1
    exact Subtype.ext (Prod.ext h1 h0)
  have e1 : finrank E (Th Λ F F' F'' β) = finrank E (ThPairs Λ F F' F'' β) := by
    have e : Th Λ F F' F'' β =
        LinearMap.range ((LinearMap.fst E S.V S.V).comp (ThPairs Λ F F' F'' β).subtype) := by
      rw [LinearMap.range_comp, Submodule.range_subtype]
      rfl
    rw [e, LinearMap.finrank_range_of_inj hfst]
  have e2 : finrank E (Th'' Λ F F' F'' β) = finrank E (ThPairs Λ F F' F'' β) := by
    have e : Th'' Λ F F' F'' β =
        LinearMap.range ((LinearMap.snd E S.V S.V).comp (ThPairs Λ F F' F'' β).subtype) := by
      rw [LinearMap.range_comp, Submodule.range_subtype]
      rfl
    rw [e, LinearMap.finrank_range_of_inj hsnd]
  apply Submodule.eq_of_le_of_finrank_le thLe''Q
  have h1 := finrankHpQ hdim n'
  have h2 := finrankHpQ hdim n''
  rw [hTh] at e1
  omega
end PI.UnitaryGroupMassFormula.ScalEquivGen
