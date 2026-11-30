-- Prove2me | solution 1 for GlobalTheory.LocLanglands.CuspModel.cuspLaws_of_lawsLit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:15:42.759317+00:00
-- url     : https://prove2.me/submissions/9758328f-3661-4d2a-919c-2da546f15e96

import Mathlib
import Definitions.hex_ae.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CuspLaws
import Definitions.hex_f6.hex_f0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_HasPairGammaZeroIff
import Definitions.hex_f0.hex_85.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsSteinberg_c89f3f0c88ae6baa
import Definitions.hex_e3.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AddCharConductorAndHaarIntegersExist
import Definitions.hex_01.hex_04.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyEquivContraOfChar
import Definitions.hex_fe.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SmoothContragredientIrreducibleAndReflexive
import Definitions.hex_f8.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CuspLawsOfLawsLit
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_b6.hex_a6.Thm_GlobalTheory_LocLanglands_GammaModel_hasPairGamma_succ_iff
import Theorems.hex_b2.hex_4b.Thm_GlobalTheory_LocLanglands_lpChar_lpOfChar
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_e3.hex_bb.Thm_GlobalTheory_SplitWeil_exists_hasConductor_of_continuous
import Theorems.hex_53.hex_2b.Thm_PI_CharIdemW_central


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel Matrix Polynomial
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.LocLanglands GlobalTheory.LocLanglands.CuspModel
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
  {a : Weil h →* (w.adicCompletion E)ˣ} {ha : IsLocalArtin h a}
  {e : AddChar (w.adicCompletion E) Circle → WD h → ℂˣ} {r rc : IrrGL (w.adicCompletion E) → WD h}
namespace GlobalTheory.LocLanglands.CuspModel
theorem _root_.solution (H : LawsLit a ha e rc)
    (hgap : ∀ ψ : AddChar (w.adicCompletion E) Circle, Continuous ψ → ψ ≠ 1 →
      ∀ x y : IrrGL (w.adicCompletion E), x.IsCusp → y.IsCusp → y.1 + 1 < x.1 →
        HasPairGamma ψ x.rep y.rep (e ψ ((rc x).lpChar (rc y)))) : CuspLaws a ha e rc where
  bij := ⟨fun x hx => (H.cusp x).1 hx, H.bij.1.injOn, fun y hy => by
    obtain ⟨x, rfl⟩ := H.bij.2 y
    exact ⟨x, (H.cusp x).2 hy, rfl⟩⟩
  dim x _ := H.dim x
  twist x _ χ hχ := by rw [H.twist, H.one, lpChar_lpOfChar]
  central x _ := H.central x
  dual x y _ _ := by
    rintro ⟨n, π, π', rfl, rfl, hd⟩
    exact H.dual n π π' hd
  eps ψ hc h1 x y hx hy hlt := by
    rcases (Nat.succ_le_of_lt hlt).eq_or_lt with h2 | h2
    · obtain ⟨n, c⟩ := x
      obtain ⟨m, d⟩ := y
      obtain rfl : m + 1 = n := h2
      obtain ⟨t, ht⟩ := exists_hasConductor_of_continuous ψ hc h1
      have := H.eps ψ hc h1 m c.rep d.rep hx.2
      rw [show cls c.rep = ⟨m + 1, c⟩ from congrArg (Sigma.mk _) c.cl_rep,
        show cls d.rep = ⟨m, d⟩ from congrArg (Sigma.mk _) d.cl_rep] at this
      exact (GammaModel.hasPairGamma_succ_iff ht _ _ _).2 this
    · exact hgap ψ hc h1 x y hx hy h2
end GlobalTheory.LocLanglands.CuspModel
