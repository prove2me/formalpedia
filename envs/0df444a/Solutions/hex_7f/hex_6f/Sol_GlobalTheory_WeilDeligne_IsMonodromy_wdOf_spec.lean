-- Prove2me | solution 1 for GlobalTheory.WeilDeligne.IsMonodromy.wdOf_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T16:00:05.505259+00:00
-- url     : https://prove2.me/submissions/2b61b203-2f2f-4aea-875c-b9c95127ef16

import Mathlib
import Definitions.hex_cf.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CharpolyEqOfIsNilpotentSub
import Definitions.hex_01.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuationApplyOfWild
import Definitions.hex_ec.hex_10.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCongOfCongOnFixed
import Definitions.hex_87.hex_94.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_WeilDeligneParamMonodromyEqZeroIff
import Theorems.hex_6b.hex_f1.Thm_GlobalTheory_WeilDeligne_exists_isFrobSS


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial Module IsNilpotent
open GlobalTheory GlobalTheory.WeilDeligne
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
variable {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
variable {l : ℕ} [Fact l.Prime] {n : Type} [Fintype n] [DecidableEq n]
variable {t : Ine (F := E) A →* Multiplicative ℤ_[l]} {r : G E Ω →* GL n (Qbar l)}
  {N : Matrix n n (Qbar l)} {φ : Weil h} {ι : Qbar l ≃+* ℂ}
  (hl : ((l : ℕ) : 𝓞 E) ∉ w.asIdeal)
namespace GlobalTheory.WeilDeligne
namespace IsMonodromy
theorem _root_.solution (ht : IsTameChar t) (hN : IsMonodromy t r N) (hφ : deg φ = 1)
    (ι : Qbar l ≃+* ℂ) : ∃ a : WDRep h (n → ℂ),
      IsFrobSS (hN.rep hl ht hφ ι) (toEndC ι N) a ∧ wdOf h hl ι r = WD.mk a := by
  obtain ⟨a, ha⟩ := hN.exists_isFrobSS hl ht hφ ι
  exact ⟨a, ha, IsWDOf.wdOf_eq hl ⟨t, ht, φ, hφ, N, a, hN, ha, rfl⟩⟩
end IsMonodromy
end GlobalTheory.WeilDeligne
