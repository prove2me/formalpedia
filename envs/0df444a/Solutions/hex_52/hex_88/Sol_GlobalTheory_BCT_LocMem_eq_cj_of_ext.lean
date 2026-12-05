-- Prove2me | solution 1 for GlobalTheory.BCT.LocMem.eq_cj_of_ext
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:00:36.447408+00:00
-- url     : https://prove2.me/submissions/f63eb4ce-55fa-4061-9c76-49156485fda5

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_02.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteAdelicUnitaryPointLocalComponentMemLocalUn

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.BCT GlobalTheory.BCT.LocMem
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
theorem solution (w u : Pl E) (hu : u = w) (f : u.adicCompletion E →+* w.adicCompletion E) (hf : Continuous f)
    (hext : ∀ k : E, f (algebraMap E _ k) = algebraMap E _ (IsCMField.complexConj E k)) (b : Af E) :
    f (pLoc E u b) = cj w (pLoc E w b) := by
  subst hu
  have hex : ∃ s : u.adicCompletion E →+* u.adicCompletion E, Continuous s ∧
      ∀ x : E, s (algebraMap E _ x) = algebraMap E _ (IsCMField.complexConj E x) := ⟨f, hf, hext⟩
  have hcj : cj u = hex.choose := by
    unfold cj
    rw [dif_pos hex]
  have hfs : (f : u.adicCompletion E → u.adicCompletion E) = hex.choose :=
    (HeightOneSpectrum.denseRange_algebraMap E u).equalizer hf hex.choose_spec.1
      (funext fun k => by simp only [Function.comp_apply, hext, hex.choose_spec.2])
  rw [hcj, ← hfs]
