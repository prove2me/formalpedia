-- Prove2me | solution 1 for GlobalTheory.Cyc.Graded.graded_of_theta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:11:19.581373+00:00
-- url     : https://prove2.me/submissions/68cf5e00-28a9-4487-8ea9-b321c9aba078

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_42.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFontaineThetaOnAinfStatement
import Definitions.hex_fd.hex_64.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_XiGradedPieceIsoTwistedOC
import Theorems.hex_9d.hex_4b.Thm_GlobalTheory_Cyc_Graded_mem_OC_iff
import Theorems.hex_36.hex_b5.Thm_GlobalTheory_Cyc_Graded_norm_OC
import Theorems.hex_37.hex_c7.Thm_GlobalTheory_Cyc_Graded_theta_alg
import Theorems.hex_7e.hex_11.Thm_GlobalTheory_Cyc_Graded_theta_lambda
import Theorems.hex_73.hex_c4.Thm_GlobalTheory_Cyc_Graded_toM_bij
import Theorems.hex_03.hex_b5.Thm_GlobalTheory_Cyc_Graded_toM_mem
import Theorems.hex_b5.hex_0f.Thm_GlobalTheory_Cyc_Graded_toM_smul
import Theorems.hex_9d.hex_f6.Thm_GlobalTheory_Cyc_Graded_toM_act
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
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
open GlobalTheory GlobalTheory.Cyc GlobalTheory.Cyc.Graded
variable {l : ℕ} [Fact l.Prime]
variable {P : LocPrime l} (AI : LocAinf l P)
namespace GlobalTheory.Cyc.Graded
theorem _root_.solution (θ : Ainf l →+* OC l) (hθ : IsTheta AI θ) (i : ℤ) :
    ∃ Φ : Qab (AinfSub l) (xiU AI) i (i + 1) →+ PadicComplex l, Function.Injective Φ ∧
      Set.range Φ = {y | ‖y‖ ≤ 1} ∧ (∀ (z : ℤ_[l]) x, Φ (z • x) = zC z * Φ x) ∧
      ∀ g : GQ l, g (P.ζQ 1) = P.ζQ 1 → ∀ x,
        Φ (actQab (xiOK AI) i (i + 1) g x) = chiC P.χQ i g * AI.actC g (Φ x) := by
  let θ' : Ainf l →+* PadicComplex l := (PadicComplexInt l).subtype.comp θ
  have hθ' : ∀ a, θ' a = ((θ a : OC l) : PadicComplex l) := fun _ => rfl
  have hker : ∀ a, θ' a = 0 ↔ AI.ξ ∣ a := by
    intro a
    rw [← hθ.2.2.2.1 a, hθ']
    exact ZeroMemClass.coe_eq_zero
  let e := AddEquiv.ofBijective (toM AI i) (toM_bij AI i)
  let f : Mxi (AinfSub l) (xiU AI) i →+ PadicComplex l :=
    θ'.toAddMonoidHom.comp e.symm.toAddMonoidHom
  have hf : ∀ a, f (toM AI i a) = θ' a := fun a => congrArg θ' (e.symm_apply_apply a)
  let Φ : Qab (AinfSub l) (xiU AI) i (i + 1) →+ PadicComplex l :=
    QuotientAddGroup.lift
      ((Mxi (AinfSub l) (xiU AI) (i + 1)).comap (Mxi (AinfSub l) (xiU AI) i).subtype).toAddSubgroup f
      (by
        intro x hx
        obtain ⟨a, rfl⟩ := (toM_bij AI i).2 x
        rw [AddMonoidHom.mem_ker, hf, hker]
        exact (toM_mem AI i a).1 hx)
  have hΦ : ∀ a, Φ (Submodule.Quotient.mk (toM AI i a)) = θ' a := fun a => hf a
  have hsurj : ∀ x : Qab (AinfSub l) (xiU AI) i (i + 1), ∃ a, x = Submodule.Quotient.mk (toM AI i a) := by
    intro x
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨a, rfl⟩ := (toM_bij AI i).2 y
    exact ⟨a, rfl⟩
  refine ⟨Φ, ?_, ?_, ?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨a, rfl⟩ := hsurj x
    rw [hΦ, hker] at hx
    exact (Submodule.Quotient.mk_eq_zero _).2 ((toM_mem AI i a).2 hx)
  · ext y
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨a, rfl⟩ := hsurj x
      rw [Set.mem_setOf_eq, hΦ]
      exact norm_OC _
    · intro hy
      obtain ⟨a, ha⟩ := hθ.2.1 ⟨y, (mem_OC_iff y).2 hy⟩
      exact ⟨_, by rw [hΦ a, hθ', ha]⟩
  · intro z x
    obtain ⟨a, rfl⟩ := hsurj x
    rw [← Submodule.Quotient.mk_smul, toM_smul, hΦ, hΦ, map_mul, hθ', theta_alg]
  · intro g hg x
    obtain ⟨a, rfl⟩ := hsurj x
    obtain ⟨lam, h1, h2⟩ := toM_act AI i g
    have h3 := theta_lambda AI θ hθ g hg lam h1
    have h4 : actQab (xiOK AI) i (i + 1) g (Submodule.Quotient.mk (toM AI i a)) =
        Submodule.Quotient.mk (actM (xiOK AI) i g (toM AI i a)) := rfl
    rw [h4, h2, hΦ, hΦ, map_mul, hθ' (AI.actW g a), hθ.2.2.1, hθ' a]
    congr 1
    have h5 : Units.map θ'.toMonoidHom lam =
        Units.map (algebraMap ℚ_[l] (PadicComplex l)).toMonoidHom (P.χQ g) := Units.ext h3
    have h6 := congrArg (fun u : (PadicComplex l)ˣ => ((u ^ i : (PadicComplex l)ˣ) : PadicComplex l)) h5
    beta_reduce at h6
    rw [← map_zpow, ← map_zpow] at h6
    exact h6
end GlobalTheory.Cyc.Graded
