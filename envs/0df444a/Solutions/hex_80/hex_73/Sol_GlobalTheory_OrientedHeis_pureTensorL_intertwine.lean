-- Prove2me | solution 1 for GlobalTheory.OrientedHeis.pureTensorL_intertwine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T16:19:05.627564+00:00
-- url     : https://prove2.me/submissions/76ad43a3-c5a5-40e8-b7f7-781ad72b6dab

import Mathlib
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_f0.hex_19.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EqZeroOfLintegralEqZero
import Definitions.hex_84.hex_63.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_PureTensorLIntertwine
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.OrientedHeis
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.OrientedHeis
theorem _root_.solution {ι X : Type} (p : (X → ℂ) → Prop) (p0 : p 0) (padd : ∀ a b, p a → p b → p (a + b))
    (psmul : ∀ (c : ℂ) a, p a → p (c • a)) (A A' : ι → (X → ℂ) → (X → ℂ)) (Φ : Module.End ℂ (X → ℂ))
    (hA : ∀ i f, p f → p (A i f) ∧ Φ (A i f) = A' i (Φ f)) (f : X → ℂ) (hf : p f) (P : MvPolynomial ι ℂ) :
    p (pureTensorL A f P) ∧ Φ (pureTensorL A f P) = pureTensorL A' (Φ f) P := by
  have hl : ∀ l : List ι, p (l.foldr (fun i g => A i g) f) ∧
      Φ (l.foldr (fun i g => A i g) f) = l.foldr (fun i g => A' i g) (Φ f) := by
    intro l
    induction l with
    | nil => exact ⟨hf, rfl⟩
    | cons i l ih =>
      rw [List.foldr_cons, List.foldr_cons, ← ih.2]
      exact hA i _ ih.1
  have hm : ∀ (B : ι → (X → ℂ) → (X → ℂ)) (g : X → ℂ) (k : ι →₀ ℕ) (c : ℂ),
      pureTensorL B g (MvPolynomial.monomial k c) = c • opPow B k g := by
    intro B g k c
    have e : MvPolynomial.monomial k c = c • MvPolynomial.basisMonomials ι ℂ k := by
      rw [MvPolynomial.coe_basisMonomials, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [e, map_smul]
    unfold pureTensorL
    rw [Module.Basis.constr_basis]
  induction P using MvPolynomial.induction_on' with
  | monomial k c =>
    rw [hm, hm, map_smul]
    exact ⟨psmul c _ (hl _).1, congrArg (c • ·) (hl _).2⟩
  | add P Q hP hQ =>
    rw [map_add, map_add, map_add, hP.2, hQ.2]
    exact ⟨padd _ _ hP.1 hQ.1, rfl⟩
end GlobalTheory.OrientedHeis
