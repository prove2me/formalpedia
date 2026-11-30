-- Prove2me | solution 1 for GlobalTheory.Harm.theta_letter_dictionary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T02:03:04.980492+00:00
-- url     : https://prove2.me/submissions/637078fc-76bb-4a5f-a10f-0555f0147256

import Mathlib
import Definitions.hex_4e.hex_65.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CoordLetterEquivApplyConjugate
import Definitions.hex_68.hex_45.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsShortHarmonicFamilyLinear
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_5b.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ThetaLetterEquivConjugate
import Theorems.hex_ef.hex_46.Thm_GlobalTheory_Harm_HHa_eq_zero_or_rowHighest
import Theorems.hex_81.hex_95.Thm_GlobalTheory_Harm_mem_symO_iff_rename

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField
open GlobalTheory GlobalTheory.Harm
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
namespace GlobalTheory.Harm
theorem _root_.solution :
    ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H)
      (c : Coeff l) (n : ℕ) [Fintype {τ : E →+* ℂ // InPsi H τ}],
      ∃ e : LtN Dw n ≃ GlobalTheory.Harm.Var {τ : E →+* ℂ // InPsi H τ} Dw.p Dw.q (Fin n),
        (∀ (Λ : GenLat E n) (P : MvPolynomial (LtN Dw n) c.F), P ∈ Formalism.L2.Pj.symO c Λ ↔
          MvPolynomial.rename e P ∈ GlobalTheory.Harm.symO Dw.p Dw.q
            (fun t : {τ : E →+* ℂ // InPsi H τ} => embF c t.1) Λ.La) ∧
        ∀ (a : (E →+* ℂ) × ℕ → ℕ),
          (∀ P : MvPolynomial (LtN Dw n) c.F, P ∈ HHa Dw.mult n c.F ComplexEmbedding.conjugate
            (InPsi H) (fun τ i => a (τ, i)) → P = 0) ∨
          ∃ (k : {τ : E →+* ℂ // InPsi H τ} → Fin Dw.p → ℕ)
            (k' : {τ : E →+* ℂ // InPsi H τ} → Fin Dw.q → ℕ),
            GlobalTheory.Harm.typeDegree k k' = DF Dw a ∧
            ∀ P : MvPolynomial (LtN Dw n) c.F, P ∈ HHa Dw.mult n c.F ComplexEmbedding.conjugate
              (InPsi H) (fun τ i => a (τ, i)) ↔
              MvPolynomial.rename e P ∈ GlobalTheory.Harm.rowHighest c.F k k' := by
  intro E _ _ _ H Dw l c n _
  refine ⟨thetaLetterEquiv Dw n, fun Λ P => mem_symO_iff_rename Dw c Λ P, fun a => ?_⟩
  exact HHa_eq_zero_or_rowHighest (n := n) (K := c.F) (Ψ := InPsi H) (ComplexEmbedding.involutive_conjugate E) (not_mem_hostType_iff H)
    (fun _ => mult_of_mem Dw) (fun _ => mult_conjEmb_of_mem Dw) (fun τ i => a (τ, i))
end GlobalTheory.Harm
