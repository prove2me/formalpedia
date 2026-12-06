-- Prove2me | solution 1 for GlobalTheory.HeightCounting.FormsStep.sig_of_fg
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T02:50:39.720205+00:00
-- url     : https://prove2.me/submissions/9e5602d3-60dd-47af-a3a7-b743a269bad3

import Mathlib
import Definitions.hex_92.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExponentAndTwistData
import Definitions.hex_c6.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LatticeInIsotypicSupStatement
import Definitions.hex_86.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseChangeInfLatticeEqSubspaceStatement
import Definitions.hex_75.hex_60.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistedLatticeFinitelyGeneratedSpanning
import Definitions.hex_17.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSignatureDataSpan
import Theorems.hex_54.hex_dd.Thm_GlobalTheory_HeightCounting_FormsStep_eigenvalue_integral_of_baseChange
import Theorems.hex_20.hex_5b.Thm_GlobalTheory_HeightCounting_FormsStep_sigDataOf_spec
import Theorems.hex_57.hex_d5.Thm_GlobalTheory_HeightCounting_FormsStep_sigEig_off
import Theorems.hex_8c.hex_95.Thm_GlobalTheory_HeightCounting_FormsStep_sigEig_on
import Theorems.hex_48.hex_96.Thm_GlobalTheory_HeightCounting_FormsStep_span_eig_BI
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX
  GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
open scoped TensorProduct
namespace GlobalTheory.HeightCounting.FormsStep
section Lat
variable (D : D7) (T : TwR D.LL0 D.nd) (S : RatDat D.ntw) (In : RatIn D S)
end Lat
end GlobalTheory.HeightCounting.FormsStep
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX
  GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep NumberField IsDedekindDomain Polynomial
open scoped TensorProduct
open GlobalTheory GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep
theorem solution (hfg : ∀ (D : D7) (S : RatDat D.ntw) (In : RatIn D S) (T : TwR D.LL0 D.nd) (i : T.Tw) (j : ℕ) (b : Bool),
    (BsupT D T S i j b).FG ∧
      Submodule.span (FractionRing (T.O i)) (BsupT D T S i j b : Set (FmT D T S i j b)) = ⊤) : ∀ (D : D7) (cf : CharFrame D) (jE : D.host.E →+* Qb) (A : SideA D cf jE) (S : RatDat D.ntw)
    (In : RatIn D S) (b0 b1 : Big D) (Sx : Finset (PlE D.host)) (T : TwR D.LL0 D.nd) (Sp : RingSpec D cf b0 b1 Sx T)
    (hst : HkStab D T S In), In.Sb ⊆ Sx → (∀ x : D.LL0, star (x : D.what₂.LL) ∈ D.LL0) →
    ∃ sd : SigData D T,
      (∀ i j b, 1 ≤ j → j ≤ D.R.m →
        Submodule.span (FractionRing (T.O i))
          {x : TensorProduct (T.O i) (FractionRing (T.O i)) ↥(BI D T S In i j b) | ∃ s : sd.Sig i, sd.jS i s = j ∧
            sd.side i s = b ∧ ∀ k P, 1 ≤ k → k ≤ D.R.r → IsSplitPl D.host P → P ∉ T.S0 i →
              ((hkB D T S In hst i j b k P).baseChange (FractionRing (T.O i))) x =
                algebraMap (T.O i) (FractionRing (T.O i)) (sd.hEig i s k P) • x} = ⊤) ∧
      (∀ i (s s' : sd.Sig i), sd.jS i s = sd.jS i s' → sd.side i s = sd.side i s' →
        (∀ k P, 1 ≤ k → k ≤ D.R.r → IsSplitPl D.host P → P ∉ T.S0 i → sd.hEig i s k P = sd.hEig i s' k P) → s = s') ∧
      (∀ i s, D.what₂.isot (sd.jS i s) (sd.rowS i s) ≠ ⊥ ∧ D.nd.goodRow (sd.rowS i s)) ∧
      (∀ i s k P, 1 ≤ k → k ≤ D.R.r → IsSplitPl D.host P → P ∉ T.S0 i →
        algebraMap (T.O i) (FractionRing (T.O i)) (sd.hEig i s k P) =
          algebraMap (T.O i) (FractionRing (T.O i)) (cHkT D T i (sd.side i s) P : T.O i) ^ k *
            readT D T i (sd.side i s) (In.eig (sd.jS i s) (sd.rowS i s) k P)) ∧
      ∀ i s P, sd.hEig i s 0 P = 1 := by
  intro D cf jE A S In b0 b1 Sx T Sp hst hSb hstar
  refine ⟨sigDataOf D T In, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j b h1 h2
    haveI : Module.Finite (T.O i) ↥(BI D T S In i j b) :=
      Module.Finite.iff_fg.mpr (fg_BI D T S In (fun i j b => (hfg D S In T i j b).1) i j b)
    rw [eq_top_iff, ← span_eig_BI D cf jE A S In b0 b1 Sx T Sp hst hSb hstar (fun i j b => (hfg D S In T i j b).2) i j b h1 h2]
    refine Submodule.span_le.mpr ?_
    rintro y ⟨σ, hσ, hy⟩
    by_cases hy0 : y = 0
    · rw [hy0]
      exact Submodule.zero_mem _
    have hint : ∀ k P, sigVal D T i k P → ∃ a : T.O i,
        algebraMap (T.O i) (FractionRing (T.O i)) a = sigLam D T In i j b σ k P :=
      fun k P hv => eigenvalue_integral_of_baseChange _ y hy0 _ (hy k P hv)
    let x : SigIdx D T In i := ⟨(⟨j, Nat.lt_succ_of_le h2⟩, b, σ), h1, hσ.1, hσ.2, hint⟩
    refine Submodule.subset_span ⟨⟨sigSys D T In i x, x, rfl⟩, rfl, rfl, fun k P hk1 hk2 hsp hP => ?_⟩
    rw [hy k P ⟨hk1, hk2, hsp, hP⟩]
    congr 1
    exact (sigEig_on D T In i x k P ⟨hk1, hk2, hsp, hP⟩).symm
  · intro i s s' h1 h2 h3
    have e1 := sigDataOf_spec D T In i s
    have e2 := sigDataOf_spec D T In i s'
    apply Subtype.ext
    refine Prod.ext h1 (Prod.ext h2 ?_)
    funext k P
    by_cases hv : sigVal D T i k P
    · exact h3 k P hv.1 hv.2.1 hv.2.2.1 hv.2.2.2
    · change s.1.2.2 k P = s'.1.2.2 k P
      rw [← e1, ← e2]
      change sigEig D T In i _ k P = sigEig D T In i _ k P
      rw [sigEig_off D T In i _ k P hv, sigEig_off D T In i _ k P hv]
  · intro i s
    have e1 := sigDataOf_spec D T In i s
    have hj : s.1.1 = (s.2.choose.1.1 : ℕ) := (congrArg Prod.fst e1).symm
    show D.what₂.isot s.1.1 s.2.choose.1.2.2 ≠ ⊥ ∧ D.nd.goodRow s.2.choose.1.2.2
    rw [hj]
    exact ⟨s.2.choose.2.2.1, s.2.choose.2.2.2.1⟩
  · intro i s k P hk1 hk2 hsp hP
    have e1 := sigDataOf_spec D T In i s
    have hj : s.1.1 = (s.2.choose.1.1 : ℕ) := (congrArg Prod.fst e1).symm
    have hb : s.1.2.1 = s.2.choose.1.2.1 := (congrArg (fun p => p.2.1) e1).symm
    have hh : s.1.2.2 = sigEig D T In i s.2.choose := (congrArg (fun p => p.2.2) e1).symm
    show algebraMap (T.O i) (FractionRing (T.O i)) (s.1.2.2 k P) =
      algebraMap (T.O i) (FractionRing (T.O i)) (cHkT D T i s.1.2.1 P : T.O i) ^ k *
        readT D T i s.1.2.1 (In.eig s.1.1 s.2.choose.1.2.2 k P)
    rw [hh, hj, hb]
    exact sigEig_on D T In i _ k P ⟨hk1, hk2, hsp, hP⟩
  · intro i s P
    have e1 := sigDataOf_spec D T In i s
    have hh : s.1.2.2 = sigEig D T In i s.2.choose := (congrArg (fun p => p.2.2) e1).symm
    show s.1.2.2 0 P = 1
    rw [hh]
    exact sigEig_off D T In i _ 0 P (fun h => absurd h.1 (by omega))
