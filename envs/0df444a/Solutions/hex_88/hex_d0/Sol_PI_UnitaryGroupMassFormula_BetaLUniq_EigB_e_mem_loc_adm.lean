-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.BetaLUniq.EigB.e_mem_loc_adm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T11:27:08.846264+00:00
-- url     : https://prove2.me/submissions/58ba2d71-adb6-457c-8666-94e9e243d8a7

import Mathlib
import Definitions.hex_49.hex_58.Def_Formalism_PeriodIntegrals_BetaLUniq
import Definitions.hex_fd.hex_02.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Lemmas
import Definitions.hex_18.hex_98.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_EqZeroOfNormLtOne
import Definitions.hex_6f.hex_4f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_FlagVectorMemLocalization
import Theorems.hex_13.hex_2f.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_EigB_flag_vector_mem_localization

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat IsDedekindDomain
open PI.UnitaryGroupMassFormula.BetaLUniq.EigA
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.BetaLUniq PI.UnitaryGroupMassFormula.BetaLUniq.EigB
variable {E : Type} [Field E] [NumberField E] [StarRing E]
variable {S : HSpace E}
variable (Λ : Submodule (𝓞 E) S.V)
variable {Λ}
namespace PI.UnitaryGroupMassFormula.BetaLUniq.EigB
theorem _root_.solution {g r : ℕ} {T T' : E} {F : LFlag S r T} {F' : LFlag S r T'}
    {ξ : Matrix (Fin (r + 1)) (Fin (r + 1)) (𝓞 E)} (hFC : IsFixedConv Λ g F) (hA : AdmWit Λ g F F' ξ)
    (Q : HeightOneSpectrum (𝓞 E)) (hgQ : (g : 𝓞 E) ∈ Q.asIdeal) (a : Fin r) :
    haveI := Q.isPrime;
    F.fl.e a ∈ Formalism.HermitianLatticesTheory.localization₂ Q.asIdeal (Ideal.span {(g : 𝓞 E)} • Λ ⊔ XLam Λ F') := by
  suffices h : ∀ n : ℕ, ∀ a : Fin r, a.val < n → F.fl.e a ∈
      (haveI := Q.isPrime; Formalism.HermitianLatticesTheory.localization₂ Q.asIdeal (Ideal.span {(g : 𝓞 E)} • Λ ⊔ XLam Λ F')) from
    h r a a.2
  intro n
  induction n with
  | zero => intro a ha; omega
  | succ n ihn =>
    intro a ha
    exact flag_vector_mem_localization hFC hA Q hgQ a (fun c hc => ihn c (by omega))
end PI.UnitaryGroupMassFormula.BetaLUniq.EigB
