-- Prove2me | solution 1 for GlobalTheory.ExpFrame.Tests.weight_unique
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:14:46.009745+00:00
-- url     : https://prove2.me/submissions/b57ce97a-e4fc-49ad-ac55-0eb8c1b1e69b

import Mathlib
import Definitions.hex_65.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TwoClassFrameHasLevelSetting
import Definitions.hex_74.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BlockPairCycPow
import Definitions.hex_d1.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockDataOfCongruentHeckeSystem
import Definitions.hex_0e.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLocalPrimeAinf
import Definitions.hex_fc.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DenseRangeOfIsAlgClosed
import Definitions.hex_c2.hex_96.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HeightTrivialParameterEqZero
import Theorems.hex_6e.hex_d7.Thm_GlobalTheory_ExpFrame_Tests_jumps_unique
import Theorems.hex_b6.hex_9b.Thm_GlobalTheory_Published_ChebotarevDegreeOne_eq_of_frob
import Theorems.hex_50.hex_ca.Thm_GlobalTheory_absNorm_prime_iff_inertiaDeg_eq_one_and_finite_ramified
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.HeckeGal GlobalTheory.Pst GlobalTheory.TripleGal GlobalTheory.Published.CharAboveModel
open Formalism.CohomologicalDescent.DepthNonnegative Formalism.CohomologicalDescent.LogSmallConstantBounds Formalism.CohomologicalDescent.ShortWeightBounds Formalism.CohomologicalDescent.LD
open GlobalTheory GlobalTheory.ExpFrame GlobalTheory.ExpFrame.Tests
variable (l : ℕ) [Fact l.Prime]
variable {E Ω : Type} [Field E] [NumberField E] [IsCMField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
theorem solution (hC : GlobalTheory.Published.ChebotarevDegreeOne) {inc : Unit → (E →+* Qbar l)} {W : Wts Unit} {F : Frame l Unit parOne.Nr}
    {Bk : (F.I → Qbar l) → Prop} (h : GalSide Ω inc parOne W F Bk) {mu mu' : Unit → ℕ → ℕ} {θ : F.I → Qbar l}
    (h1 : F.IsEig mu θ) (h2 : F.IsEig mu' θ) : mu () 0 = mu' () 0 := by
  obtain ⟨Pl, pt, Fn, ep, -, hG, -⟩ := h
  have ha : ∀ m : ℕ → ℕ, Antitone (res parOne.Nr m) := fun m a b _ => by
    rw [Subsingleton.elim (α := Fin 1) a b]
  obtain ⟨r, J, hJ, hr, hR⟩ := hG mu θ (fun _ => ha _) h1
  obtain ⟨r', J', hJ', hr', hR'⟩ := hG mu' θ (fun _ => ha _) h2
  have hz := continuous_zpow (G := G E Ω) (Fn.sgn : ℤ)
  have e : (fun σ : G E Ω => r (σ ^ (Fn.sgn : ℤ))) = fun σ => r' (σ ^ (Fn.sgn : ℤ)) := by
    refine hC.eq_of_frob Fn.cofin (hr.1.comp hz) (hr'.1.comp hz) fun v hv hd B hB σ hσ => ?_
    have hpr : (Ideal.absNorm v.asIdeal).Prime := ((GlobalTheory.absNorm_prime_iff_inertiaDeg_eq_one_and_finite_ramified E).1 v).2 hd
    have hv' : v ∈ Set.range Fn.lab := by
      by_contra h; exact hv ⟨hpr, h⟩
    obtain ⟨P0, rfl⟩ := hv'
    have e1 := (hR P0 B σ hB hσ).trans (hR' P0 B σ hB hσ).symm
    have key : ∀ M M' : Matrix (Fin 1) (Fin 1) (Qbar l), M.charpoly.reverse = M'.charpoly.reverse → M = M' := fun M M' hM => by
      rw [Matrix.reverse_charpoly, Matrix.reverse_charpoly] at hM
      have := congrArg (Polynomial.coeff · 1) hM
      simp [Matrix.charpolyRev, Polynomial.coeff_one] at this
      ext a b
      fin_cases a; fin_cases b
      exact this
    exact Units.ext (key _ _ e1)
  have e2 : r = r' := MonoidHom.ext fun σ => by
    have := congrFun e (σ ^ (Fn.sgn : ℤ))
    rwa [← zpow_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, zpow_one] at this
  subst e2
  have e3 := congrFun (jumps_unique hr hr') (ep (inc ()))
  have e4 : J (ep (inc ())) (0 : Fin 1) = J' (ep (inc ())) (0 : Fin 1) := by
    have e5 : ∀ f : Fin 1 → ℤ, Finset.univ.val.map f = {f 0} := fun f => by simp
    exact Multiset.singleton_inj.1 ((e5 _).symm.trans (e3.trans (e5 _)))
  rw [(hJ () (0 : Fin 1)).1, (hJ' () (0 : Fin 1)).1] at e4
  simpa [Formalism.CohomologicalDescent.UnitNormBounds.UN] using e4
