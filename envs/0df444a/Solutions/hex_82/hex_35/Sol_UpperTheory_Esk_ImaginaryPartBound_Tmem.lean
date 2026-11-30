-- Prove2me | solution 1 for UpperTheory.Esk.ImaginaryPartBound.Tmem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T00:16:27.464978+00:00
-- url     : https://prove2.me/submissions/7d54b2de-de6c-4e43-9bc4-39bb70558bf5

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_f4.hex_07.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ImaginaryPartBoundProof
import Theorems.hex_11.hex_a7.Thm_UpperTheory_Esk_ImaginaryPartBound_rep_spec
import Theorems.hex_0c.hex_6d.Thm_UpperTheory_Esk_Dat_mk_smulO


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk UpperTheory.Esk.ImaginaryPartBound
open UpperTheory.Esk
variable {F I Gf : Type} [Field F] [Group Gf] [Fintype I] (D : Dat F I Gf)
namespace UpperTheory.Esk.ImaginaryPartBound
theorem _root_.solution (a : Gf) (δ : GL (Fin 2) F) (γ : PG F) (ω : D.Om)
    (hs : γ • ω = (show D.Om from ((D.rep ω * a : Gf) : Gf ⧸ D.H))) :
    ((δ : PG F) * γ * (δ : PG F)⁻¹) • ((δ : PG F) • ω) ∈ T D a ((δ : PG F) • ω) := by
  have hω' : ((δ : PG F) • ω) = ((D.j δ * D.rep ω : Gf) : Gf ⧸ D.H) := by
    have := Dat.mk_smulO D δ (D.rep ω)
    try simp only at this
    rw [rep_spec D ω] at this
    exact this
  have hmem : (D.rep ((δ : PG F) • ω))⁻¹ * (D.j δ * D.rep ω) ∈ D.H :=
    QuotientGroup.eq.mp ((rep_spec D _).trans hω')
  refine ⟨_, hmem, ?_⟩
  rw [mul_smul, mul_smul, inv_smul_smul, hs]
  have h2 := Dat.mk_smulO D δ (D.rep ω * a)
  try simp only at h2
  try simp only
  rw [h2, mul_inv_cancel_left, mul_assoc]
end UpperTheory.Esk.ImaginaryPartBound
