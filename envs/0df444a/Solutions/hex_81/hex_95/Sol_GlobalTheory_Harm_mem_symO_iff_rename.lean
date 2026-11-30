-- Prove2me | solution 1 for GlobalTheory.Harm.mem_symO_iff_rename
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T01:31:02.607255+00:00
-- url     : https://prove2.me/submissions/7bfd33c2-b02f-4227-8900-94a430f29d85

import Mathlib
import Definitions.hex_4e.hex_65.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CoordLetterEquivApplyConjugate
import Definitions.hex_68.hex_45.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsShortHarmonicFamilyLinear
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_5b.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ThetaLetterEquivConjugate
import Theorems.hex_0f.hex_2a.Thm_GlobalTheory_Harm_half_cases
import Theorems.hex_de.hex_32.Thm_GlobalTheory_Harm_rename_letB_of_mem
import Theorems.hex_15.hex_0b.Thm_GlobalTheory_Harm_rename_letB_conjugate
import Theorems.hex_6c.hex_f3.Thm_GlobalTheory_Capelli_polar_apply
import Theorems.hex_7a.hex_a5.Thm_GlobalTheory_Harm_dotPairing_apply
import Theorems.hex_0e.hex_86.Thm_GlobalTheory_Harm_letterEquiv_symm_xVar
import Theorems.hex_7b.hex_4b.Thm_GlobalTheory_Harm_letterEquiv_symm_yVar
import Theorems.hex_ef.hex_60.Thm_GlobalTheory_formPairMatrix_apply
import Theorems.hex_57.hex_5a.Thm_GlobalTheory_innerFormLeft_apply
import Theorems.hex_34.hex_f0.Thm_GlobalTheory_pairingMatrix_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Capelli.polar_apply
attribute [local simp] GlobalTheory.Harm.dotPairing_apply
attribute [local simp] GlobalTheory.Harm.letterEquiv_symm_xVar
attribute [local simp] GlobalTheory.Harm.letterEquiv_symm_yVar
attribute [local simp] GlobalTheory.formPairMatrix_apply
attribute [local simp] GlobalTheory.innerFormLeft_apply
attribute [local simp] GlobalTheory.pairingMatrix_apply



set_option autoImplicit false
open MvPolynomial NumberField
open GlobalTheory GlobalTheory.Harm
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} (Dw : Datum H)
  {l : Level H} (c : Coeff l) (n : ℕ)
variable {n}
namespace GlobalTheory.Harm
theorem _root_.solution (Λ : GenLat E n) (P : MvPolynomial (LtN Dw n) c.F) :
    P ∈ Formalism.L2.Pj.symO c Λ ↔ rename (thetaLetterEquiv Dw n) P ∈
      GlobalTheory.Harm.symO Dw.p Dw.q (fun t : {τ : E →+* ℂ // InPsi H τ} => embF c t.1) Λ.La := by
  classical
  have back : ∀ Q : MvPolynomial (LtN Dw n) c.F,
      rename (thetaLetterEquiv Dw n).symm (rename (thetaLetterEquiv Dw n) Q) = Q := fun Q => by
    rw [rename_rename, Equiv.symm_comp_self]
    simp
  constructor
  · intro hP
    have hle : Formalism.L2.Pj.symO c Λ ≤ (GlobalTheory.Harm.symO Dw.p Dw.q
        (fun t : {τ : E →+* ℂ // InPsi H τ} => embF c t.1) Λ.La).toSubring.comap
          (rename (R := c.F) (thetaLetterEquiv Dw n)).toRingHom := by
      unfold Formalism.L2.Pj.symO
      rw [Subring.closure_le]
      rintro x (⟨o, rfl⟩ | ⟨σ, i, b, hb, rfl⟩)
      · show rename (thetaLetterEquiv Dw n) (C (o : c.F)) ∈ GlobalTheory.Harm.symO Dw.p Dw.q
          (fun t : {τ : E →+* ℂ // InPsi H τ} => embF c t.1) Λ.La
        rw [rename_C]
        have := Subalgebra.algebraMap_mem (GlobalTheory.Harm.symO Dw.p Dw.q
          (fun t : {τ : E →+* ℂ // InPsi H τ} => embF c t.1) Λ.La) (⟨(o : c.F), o.2⟩ : 𝓞 c.F)
        exact this
      · show rename (thetaLetterEquiv Dw n) (letB c σ i b) ∈ GlobalTheory.Harm.symO Dw.p Dw.q
          (fun t : {τ : E →+* ℂ // InPsi H τ} => embF c t.1) Λ.La
        rcases half_cases (ComplexEmbedding.involutive_conjugate E) (not_mem_hostType_iff H) σ with
          h | ⟨τ, h, rfl⟩
        · rw [rename_letB_of_mem Dw c h]
          exact Algebra.subset_adjoin (Or.inl ⟨⟨σ, h⟩, _, b, hb, rfl⟩)
        · rw [rename_letB_conjugate Dw c h]
          exact Algebra.subset_adjoin (Or.inr ⟨⟨τ, h⟩, _, b, hb, rfl⟩)
    exact hle hP
  · intro hP
    have hle : (GlobalTheory.Harm.symO Dw.p Dw.q
        (fun t : {τ : E →+* ℂ // InPsi H τ} => embF c t.1) Λ.La).toSubring ≤
          (Formalism.L2.Pj.symO c Λ).comap (rename (R := c.F) (thetaLetterEquiv Dw n).symm).toRingHom := by
      rw [GlobalTheory.Harm.symO, Algebra.adjoin_eq_ring_closure, Subring.closure_le]
      rintro x (⟨o, rfl⟩ | ⟨t, a, v, hv, rfl⟩ | ⟨t, b, v, hv, rfl⟩)
      · show rename (thetaLetterEquiv Dw n).symm (C (o : c.F)) ∈ Formalism.L2.Pj.symO c Λ
        rw [rename_C]
        exact Subring.subset_closure (Or.inl ⟨⟨(o : c.F), RingOfIntegers.isIntegral_coe o⟩, rfl⟩)
      · show rename (thetaLetterEquiv Dw n).symm (xForm t a fun k => embF c t.1 (v k)) ∈
          Formalism.L2.Pj.symO c Λ
        have := rename_letB_of_mem Dw c t.2 (a.cast (mult_of_mem Dw t.2).symm) v
        simp only [Fin.cast_cast, Fin.cast_eq_self, Subtype.coe_eta] at this
        rw [← this, back]
        exact Subring.subset_closure (Or.inr ⟨t.1, _, v, hv, rfl⟩)
      · show rename (thetaLetterEquiv Dw n).symm
          (yForm t b fun k => embF c t.1 (FD.cc (v k))) ∈ Formalism.L2.Pj.symO c Λ
        have := rename_letB_conjugate Dw c t.2 (b.cast (mult_conjEmb_of_mem Dw t.2).symm) v
        simp only [Subtype.coe_eta] at this
        have h4 : rename (thetaLetterEquiv Dw n).symm (yForm t b fun k => embF c t.1 (FD.cc (v k))) =
            letB c (ComplexEmbedding.conjugate t.1) (b.cast (mult_conjEmb_of_mem Dw t.2).symm) v := by
          rw [← back (letB c (ComplexEmbedding.conjugate t.1)
            (b.cast (mult_conjEmb_of_mem Dw t.2).symm) v), this]
          all_goals rfl
        rw [h4]
        exact Subring.subset_closure (Or.inr ⟨_, _, v, hv, rfl⟩)
    have h3 : rename (thetaLetterEquiv Dw n).symm (rename (thetaLetterEquiv Dw n) P) ∈
        Formalism.L2.Pj.symO c Λ := hle hP
    rwa [back] at h3
end GlobalTheory.Harm
