-- Prove2me | solution 1 for GlobalTheory.SphPar.parGL_dualLab_splitLab
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:13:30.844551+00:00
-- url     : https://prove2.me/submissions/319acd69-7e9d-4a73-8f02-422984213ade

import Mathlib
import Definitions.hex_f3.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisOfRegularForms
import Definitions.hex_ed.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SphericalCoefficientElementarySymm
import Theorems.hex_f3.hex_91.Thm_Formalism_UG_Final_SatakeTj
import Theorems.hex_5e.hex_75.Thm_Formalism_UG_Final_SphericalExists
import Theorems.hex_55.hex_eb.Thm_GlobalTheory_SphPar_divInd_dualLab_splitLab
import Theorems.hex_f6.hex_87.Thm_GlobalTheory_SphPar_exists_isUnifV
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsDedekindDomain NumberField Formalism.UG Formalism.IndefR.Mult GlobalTheory.SphPar Polynomial
open GlobalTheory GlobalTheory.SphPar
theorem solution (E : Type) [Field E] [NumberField E] (P : HeightOneSpectrum (𝓞 E)) (n : ℕ)
    (lab : List ℤ → Prop) (c : List ℤ → ℂ) (s : Multiset ℂ) (k : ℕ) (hs : ParGL P n lab c s) (hk : k ≤ n)
    (hl : lab (dualLab (splitLab n k))) :
    c (dualLab (splitLab n k)) = (qV E P : ℂ) ^ (((k : ℂ) * ((n : ℂ) - k)) / 2) * s.esymm k := by
  obtain ⟨hcard, h0, hpar⟩ := hs
  obtain ⟨α, hα⟩ : ∃ α : Fin n → ℂ, Finset.univ.val.map α = s := by
    induction s using Quotient.inductionOn with
    | h l =>
      have hl' : l.length = n := by simpa using hcard
      subst hl'
      refine ⟨l.get, ?_⟩
      rw [Fin.univ_val_map, List.ofFn_get]
      rfl
  have hne : ∀ i, α i ≠ 0 := fun i e => h0 (by
    rw [← hα]; exact Multiset.mem_map.2 ⟨i, Finset.mem_univ_val i, e⟩)
  obtain ⟨φ, hφ, h1, -⟩ := Final.SphericalExists E P n α hne
  obtain ⟨ϖ, hϖ⟩ := exists_isUnifV E P
  have hO : ϖ ∈ Ov E P := (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).2 (by
    unfold IsUnifV at hϖ
    rw [hϖ, ← WithZero.coe_one, WithZero.coe_le_coe, ← ofAdd_zero, Multiplicative.ofAdd_le]
    omega)
  have h2 := hpar α hα φ hφ _ hl
  rw [divInd_dualLab_splitLab E P n k hϖ, Final.SatakeTj E P n ϖ hO hϖ α hne φ hφ k hk, hα] at h2
  simpa [h1] using h2.symm
