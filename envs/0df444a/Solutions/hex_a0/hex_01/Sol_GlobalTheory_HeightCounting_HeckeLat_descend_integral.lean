-- Prove2me | solution 1 for GlobalTheory.HeightCounting.HeckeLat.descend_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T20:12:53.948485+00:00
-- url     : https://prove2.me/submissions/2171e04a-2092-41bb-b07d-1c50967226ea

import Mathlib
import Definitions.hex_92.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExponentAndTwistData
import Definitions.hex_1c.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsCentralGroupAlgebraIdempotentUniversal
import Definitions.hex_75.hex_60.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistedLatticeFinitelyGeneratedSpanning
import Definitions.hex_c9.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GoodTwistSideFormsLeSpanGoodLiftForms
import Definitions.hex_e5.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LatticeInIsotypicSup
import Definitions.hex_26.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeStableRationalLattice
import Theorems.hex_9e.hex_f0.Thm_GlobalTheory_HeightCounting_HeckeLat_exists_integral_descent
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep NumberField IsDedekindDomain Polynomial
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.HeightCounting GlobalTheory.HeightCounting.HeckeLat
attribute [local instance] GlobalTheory.HeightCounting.HeckeLat.algOKT
attribute [local instance] GlobalTheory.HeightCounting.HeckeLat.fracKT
namespace GlobalTheory.HeightCounting.HeckeLat
theorem _root_.solution (D : D7) (T : TwR D.LL0 D.nd) (S : RatDat D.ntw) (In : RatIn D S) (i : T.Tw) (j : ℕ) (b : Bool)
    (h1 : 1 ≤ j) (h2 : j ≤ D.R.m) :
    ∃ Φ : S.WL j →+ FmT D T S i j b, (∀ (c : ↥D.LL0) (x : S.WL j), Φ ((c : D.what₂.LL) • x) = readT D T i b c • Φ x) ∧
      (∀ (f : Module.End D.what₂.LL (S.WL j)) (fr : Module.End S.Ks ↥(WKr D S j)),
        (∀ w : ↥(WKr D S j), (fr w : S.WL j) = f w) →
        ∀ x, Φ (f x) = LinearMap.baseChange (KT D T i b) fr (Φ x)) ∧
      (∀ w : ↥(WKr D S j), Φ (w : S.WL j) = (1 : KT D T i b) ⊗ₜ[S.Ks] w) ∧
      (∀ (a : 𝓞 D.what₂.LL) (w : ↥(WKr D S j)), ∃ o : T.O i, Φ ((a : D.what₂.LL) • (w : S.WL j)) = o • Φ w) ∧
      ∃ W0 : AddSubgroup (S.WL j), (∀ w : ↥(WKr D S j), (w : S.WL j) ∈ W0) ∧
        (∀ (c : ↥D.LL0), ∀ x ∈ W0, (c : D.what₂.LL) • x ∈ W0) ∧
        ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (v : ι → κ → S.WL j), (∀ t a, v t a ∈ W0) → ∀ o : ι → T.O i,
          (∀ a, ∑ t, o t • Φ (v t a) = 0) →
          o ∈ Submodule.span (T.O i) {x : ι → T.O i | ∃ c : ι → 𝓞 ↥D.LL0,
            (∀ a, ∑ t, ((c t : ↥D.LL0) : D.what₂.LL) • v t a = 0) ∧
            ∀ t, algebraMap (T.O i) (FractionRing (T.O i)) (x t) = readT D T i b (c t)} := by
  obtain ⟨n, bs, hb, hKi, hKs, hLi, hLs⟩ := In.ks j h1 h2
  have hW : WKr D S j = (S.A j).WK := WKr_of D S h1 h2
  obtain ⟨Φ, p1, p2, p3, p4, -, p5⟩ := exists_integral_descent D.LL0 S.kKs S.kKs_spec (WKr D S j) bs (fun k => hW ▸ hb k) hKi
    (hW ▸ hKs) hLi hLs (O := T.O i) (K := KT D T i b) (readK D T i b) (fun s => rfl)
  refine ⟨Φ, p1, p2, p3, fun a w => ?_, p5⟩
  obtain ⟨o, ho⟩ := p4 a w
  refine ⟨o, ho.trans ?_⟩
  rw [← p3]
  rfl
end GlobalTheory.HeightCounting.HeckeLat
