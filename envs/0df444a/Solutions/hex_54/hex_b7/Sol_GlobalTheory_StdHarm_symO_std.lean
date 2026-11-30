-- Prove2me | solution 1 for GlobalTheory.StdHarm.symO_std
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T04:35:42.201275+00:00
-- url     : https://prove2.me/submissions/cbced24c-c8ba-4ded-8b1f-345522cc42ac

import Mathlib
import Definitions.hex_68.hex_45.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsShortHarmonicFamilyLinear
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_31.hex_44.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsShortHarmonicFamilyUnimodularStatement
import Definitions.hex_eb.hex_88.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HarmAMemSpanShort
import Theorems.hex_5c.hex_90.Thm_GlobalTheory_StdHarm_mem_std
import Theorems.hex_44.hex_a7.Thm_GlobalTheory_StdHarm_single_mem_std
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
open NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory GlobalTheory.StdHarm
open MvPolynomial
variable {E : Type} [Field E] [NumberField E]
variable [IsCMField E]
variable {H : Host E} {Dw : Datum H} {l : Level H} (c : Coeff l)
namespace GlobalTheory.StdHarm
theorem _root_.solution (n : ℕ) : Formalism.L2.Pj.symO (Dw := Dw) c (⟨stdLat E n⟩ : GenLat E n) =
    (MvPolynomial.map (σ := LtN Dw n) (algebraMap (integralClosure ℤ c.F) c.F)).range := by
  apply le_antisymm
  · refine Subring.closure_le.2 ?_
    rintro f (⟨o, rfl⟩ | ⟨σ, i, b, hb, rfl⟩)
    · exact ⟨C o, by simp⟩
    · refine Subring.sum_mem _ fun j _ => Subring.mul_mem _ ?_ ⟨X _, map_X _ _⟩
      have h : IsIntegral ℤ (embF c σ (b j)) :=
        ((mem_std b).1 hb j).map_of_comp_eq (RingHom.id ℤ) (embF c σ) (RingHom.ext_int _ _)
      exact ⟨C ⟨_, h⟩, map_C _ _⟩
  · rintro _ ⟨Q, rfl⟩
    induction Q using MvPolynomial.induction_on with
    | C o => exact Subring.subset_closure (Or.inl ⟨o, by rw [map_C]; rfl⟩)
    | add p q hp hq => rw [map_add]; exact Subring.add_mem _ hp hq
    | mul_X p s hp =>
      rw [map_mul, map_X]
      refine Subring.mul_mem _ hp (Subring.subset_closure (Or.inr ?_))
      obtain ⟨σ, i, j⟩ := s
      refine ⟨σ, i, Pi.single j 1, single_mem_std j, ?_⟩
      rw [letB, Finset.sum_eq_single j]
      · simp
      · intro k _ hk
        simp [hk]
      · simp
end GlobalTheory.StdHarm
