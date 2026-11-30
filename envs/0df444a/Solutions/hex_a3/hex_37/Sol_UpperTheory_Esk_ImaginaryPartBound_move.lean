-- Prove2me | solution 1 for UpperTheory.Esk.ImaginaryPartBound.move
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T01:01:41.353846+00:00
-- url     : https://prove2.me/submissions/26d2f838-f6e9-4bbe-852f-5c20f189b9b9

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_f4.hex_07.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ImaginaryPartBoundProof
import Theorems.hex_11.hex_a7.Thm_UpperTheory_Esk_ImaginaryPartBound_rep_spec
import Theorems.hex_94.hex_3c.Thm_UpperTheory_Esk_ImaginaryPartBound_fixX
import Theorems.hex_f6.hex_60.Thm_UpperTheory_Esk_ImaginaryPartBound_e_ne
import Theorems.hex_82.hex_35.Thm_UpperTheory_Esk_ImaginaryPartBound_Tmem
import Theorems.hex_69.hex_64.Thm_UpperTheory_Esk_ImaginaryPartBound_conj_10
import Theorems.hex_1b.hex_fb.Thm_UpperTheory_Esk_ImaginaryPartBound_htBound
import Theorems.hex_0c.hex_6d.Thm_UpperTheory_Esk_Dat_mk_smulO
import Theorems.hex_b8.hex_98.Thm_UpperTheory_Esk_Dat_mk_smulX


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
theorem _root_.solution (hE : E0d) (hD : D.Ax) (a : Gf) (c0 : ℝ) (hmink : ∀ z x, ∃ s, s ≠ 0 ∧ c0 ≤ D.Ht s z x)
    (S0 : Finset Gf) (C c : ℝ)
    (hnorm : ∀ z x, c0 ≤ D.Ht ![0, 1] z x → ∃ b : GL (Fin 2) F, b 1 0 = 0 ∧
      (∃ x' ∈ S0, ∃ h ∈ D.H, D.j b * x = x' * h) ∧ Sg C c (D.act b z))
    (Cm : ℝ) (hCm : ∀ s, s ≠ 0 → ∀ x, D.hf s (x * a⁻¹) ≤ Cm * D.hf s x)
    (γ : PG F) (ω : D.Om) (hell : D.TotEll γ.out) (hs : γ • ω = (show D.Om from ((D.rep ω * a : Gf) : Gf ⧸ D.H))) :
    ∃ δ : PG F, δ • ((γ, ω) : D.Cj × D.Om) ∈ Prod.fst '' {q | Good D C c Cm (W D S0) a q} := by
  classical
  obtain ⟨-, h2, -, -, -, -, -, -, -, h10, -⟩ := hE F I Gf D hD
  obtain ⟨z, hz⟩ := fixX D γ hell
  obtain ⟨s, hs0, hsz⟩ := hmink z (D.rep ω)
  obtain ⟨g, hg⟩ := h10 s hs0
  have he : (![0, 1] : Fin 2 → F) ≠ 0 := e_ne
  have hmov : c0 ≤ D.HtY ![0, 1] ((g : PG F) • ((ω, z) : D.Y)) := by
    rw [h2 _ he g, hg]
    exact hsz
  have hmov' : c0 ≤ D.Ht ![0, 1] ((g : PG F) • z : D.Xs) (D.rep ((g : PG F) • ω)) := hmov
  obtain ⟨b, -, ⟨x', hx', h, hh, hbx⟩, hsg⟩ := hnorm _ _ hmov'
  have hmul : (((b * g : GL (Fin 2) F)) : PG F) = (b : PG F) * (g : PG F) := rfl
  have hδz : (((b * g : GL (Fin 2) F)) : PG F) • z = D.act b ((g : PG F) • z : D.Xs) := by
    rw [hmul, mul_smul, Dat.mk_smulX]
  have hδω : (((b * g : GL (Fin 2) F)) : PG F) • ω = ((x' : Gf) : Gf ⧸ D.H) := by
    rw [hmul, mul_smul]
    have e1 : (g : PG F) • ω = ((D.rep ((g : PG F) • ω) : Gf) : Gf ⧸ D.H) := (rep_spec D _).symm
    have e2 := Dat.mk_smulO D b (D.rep ((g : PG F) • ω))
    try simp only at e2
    rw [e1, e2, hbx]
    refine QuotientGroup.eq.mpr ?_
    rw [_root_.mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
    exact inv_mem hh
  have hfixδ : ((((b * g : GL (Fin 2) F)) : PG F) * γ * (((b * g : GL (Fin 2) F)) : PG F)⁻¹) •
      ((((b * g : GL (Fin 2) F)) : PG F) • z) = (((b * g : GL (Fin 2) F)) : PG F) • z := by
    rw [mul_smul, mul_smul, inv_smul_smul, hz]
  have h10' := conj_10 D hE hD γ hell (b * g)
  have hT := Tmem D a (b * g) γ ω hs
  have hht := htBound D hE hD a Cm hCm _ _ _ hfixδ h10' hT
  refine ⟨(((b * g : GL (Fin 2) F)) : PG F),
    ((((b * g : GL (Fin 2) F)) : PG F) • ((γ, ω) : D.Cj × D.Om), (((b * g : GL (Fin 2) F)) : PG F) • z), ?_, rfl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact hfixδ
  · show Sg C c ((((b * g : GL (Fin 2) F)) : PG F) • z : D.Xs)
    rw [hδz]
    exact hsg
  · show (((b * g : GL (Fin 2) F)) : PG F) • ω ∈ W D S0
    rw [hδω]
    exact ⟨x', hx', rfl⟩
  · exact hht
  · exact hT
end UpperTheory.Esk.ImaginaryPartBound
