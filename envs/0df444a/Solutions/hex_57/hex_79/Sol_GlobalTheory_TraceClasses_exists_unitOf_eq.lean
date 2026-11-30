-- Prove2me | solution 1 for GlobalTheory.TraceClasses.exists_unitOf_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:46:20.165551+00:00
-- url     : https://prove2.me/submissions/e588b5fb-3a0b-41d0-90bf-d4210223795b

import Mathlib
import Definitions.hex_ea.hex_51.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SelfReciprocalLocalField
import Definitions.hex_56.hex_03.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsInfiniteDecomp
import Definitions.hex_28.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetGramRatOneNeZero
import Theorems.hex_1c.hex_aa.Thm_GlobalTheory_TraceClasses_exists_basis_theta
import Theorems.hex_4b.hex_05.Thm_GlobalTheory_TraceClasses_adjoin_eq_top
import Theorems.hex_67.hex_02.Thm_GlobalTheory_TraceClasses_exists_bases
import Theorems.hex_e9.hex_e4.Thm_GlobalTheory_TraceClasses_gramRat_herm
import Theorems.hex_5a.hex_57.Thm_GlobalTheory_TraceClasses_det_gramRat_one_ne_zero
import Theorems.hex_28.hex_62.Thm_GlobalTheory_TraceClasses_norm_div_mem
import Theorems.hex_f5.hex_a5.Thm_GlobalTheory_TraceClasses_isQuadraticExtension
import Theorems.hex_3d.hex_9c.Thm_GlobalTheory_TraceClasses_mk_unitOf_eq
import Theorems.hex_37.hex_3d.Thm_GlobalTheory_TraceClasses_finite_not_isValue
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_a2.hex_8e.Thm_GlobalTheory_Published_cc_det_of_herm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_3a.hex_ee.Thm_GlobalTheory_TraceClasses_exists_global


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.QuadSymbol GlobalTheory.IndefiniteRowSideFullHecke.SelfReciprocalLocalField GlobalTheory.HermLocal
open scoped TensorProduct Matrix ComplexConjugate
open GlobalTheory GlobalTheory.TraceClasses
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (P : SelfRecip E r)
variable {θ : E} (h0 : θ ≠ 0) (hθ : IsCMField.complexConj E θ = -θ) {d : plus P}
  (hd : (d : Fld P) = algebraMap E _ θ * algebraMap E _ θ)
include h0 hθ
include hd
namespace GlobalTheory.TraceClasses
theorem _root_.solution {G : Matrix (Fin r) (Fin r) E} (hG : ∀ a b, IsCMField.complexConj E (G a b) = G b a)
    (hG0 : G.det ≠ 0)
    (x : ∀ v : HeightOneSpectrum (𝓞 (maximalRealSubfield E)), (v.adicCompletion (maximalRealSubfield E) ⊗[(maximalRealSubfield E)] plus P)ˣ)
    (y : ∀ v : InfinitePlace (maximalRealSubfield E), (v.Completion ⊗[(maximalRealSubfield E)] plus P)ˣ)
    (hx : ∀ v, Isometric P _ G (x v).1) (hy : ∀ v, Isometric P _ G (y v).1)
    (hu : {v | ¬ IsUnitClass P v (x v)}.Finite) :
    ∃ t : (plus P)ˣ, (∀ v : HeightOneSpectrum (𝓞 (maximalRealSubfield E)),
        (unitOf P (v.adicCompletion (maximalRealSubfield E)) t : NormClass P (v.adicCompletion (maximalRealSubfield E))) = x v) ∧
      ∀ v : InfinitePlace (maximalRealSubfield E), (unitOf P v.Completion t : NormClass P v.Completion) = y v := by
  obtain ⟨e, e0, e1⟩ := exists_basis_theta P h0 hθ
  obtain ⟨b, B, hB⟩ := exists_bases P h0 hθ
  have := isQuadraticExtension P h0 hθ
  have e2 : e 1 * e 1 = algebraMap _ _ d := by rw [e1]; exact hd.symm
  have hT := det_gramRat_one_ne_zero P hB
  have hm : G.det / (gramRat P B 1).det ∈ maximalRealSubfield E := by
    rw [← IsCMField.complexConj_eq_self_iff, map_div₀]
    exact congrArg₂ (· / ·) (GlobalTheory.Published.cc_det_of_herm hG)
      (GlobalTheory.Published.cc_det_of_herm (gramRat_herm P B 1))
  obtain ⟨δ, hδ⟩ : ∃ δ : (maximalRealSubfield E)ˣ, ((δ : (maximalRealSubfield E)) : E) * (gramRat P B 1).det = G.det :=
    ⟨Units.mk0 ⟨_, hm⟩ fun h => div_ne_zero hG0 hT (congrArg Subtype.val h), div_mul_cancel₀ _ hT⟩
  have n1 := fun v => norm_div_mem P hB _ hδ (hx v)
  have n2 := fun w => norm_div_mem P hB _ hδ (hy w)
  obtain ⟨t, tf, ti⟩ := exists_global (F := (maximalRealSubfield E)) (E := E) e e0 e2 (adjoin_eq_top P h0 hθ) x y
    (finite_not_isValue P h0 hθ hd x hu) δ n1 n2
  exact ⟨t, fun v => mk_unitOf_eq P h0 hθ hd _ (tf v), fun v => mk_unitOf_eq P h0 hθ hd _ (ti v)⟩
end GlobalTheory.TraceClasses
