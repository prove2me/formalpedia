-- Prove2me | solution 1 for GlobalTheory.WeilDeligne.IsMonodromy.unr_wdOf_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T16:12:06.47098+00:00
-- url     : https://prove2.me/submissions/548ced41-821b-4abe-8864-c49c75a4a926

import Mathlib
import Definitions.hex_cf.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CharpolyEqOfIsNilpotentSub
import Definitions.hex_01.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuationApplyOfWild
import Definitions.hex_ec.hex_10.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCongOfCongOnFixed
import Definitions.hex_87.hex_94.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_WeilDeligneParamMonodromyEqZeroIff
import Theorems.hex_7f.hex_6f.Thm_GlobalTheory_WeilDeligne_IsMonodromy_wdOf_spec
import Theorems.hex_4e.hex_e9.Thm_GlobalTheory_WeilDeligne_WD_unr_mk
import Theorems.hex_b9.hex_46.Thm_P2M_GlobalTheory_WeilDeligne_IsFrobSS___ineIncl_523e9ebec656
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.WeilDeligne.WD.unr_mk



set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial Module IsNilpotent
open GlobalTheory GlobalTheory.WeilDeligne
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
variable {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
variable {l : ℕ} [Fact l.Prime] {n : Type} [Fintype n] [DecidableEq n]
variable {t : Ine (F := E) A →* Multiplicative ℤ_[l]} {r : G E Ω →* GL n (Qbar l)}
  {N : Matrix n n (Qbar l)} {φ : Weil h} {ι : Qbar l ≃+* ℂ}
  (hl : ((l : ℕ) : 𝓞 E) ∉ w.asIdeal)
namespace GlobalTheory.WeilDeligne
namespace IsMonodromy
theorem _root_.solution (ht : IsTameChar t) (hN : IsMonodromy t r N)
    (ι : Qbar l ≃+* ℂ) : (wdOf h hl ι r).unr ↔ ∀ σ ∈ Ine (F := E) A, r σ = 1 := by
  obtain ⟨a, ha, e⟩ := hN.wdOf_spec hl ht (deg_frob (h := h)) ι
  have key : N = 0 → ∀ σ : Ine (F := E) A, a.ρ (ineIncl h σ) = 1 ↔ r σ = 1 := by
    rintro rfl σ
    rw [ha.ρ_ineIncl (hN.isSmooth_rep hl ht _ ι), hN.rep_apply, wdMat_zero,
      map_eq_one_iff _ (toEndC_injective ι), Units.val_eq_one, coe_ineIncl]
  rw [e, WD.unr_mk, WDRep.Unr, ha.1, map_eq_zero_iff _ (toEndC_injective ι)]
  constructor
  · exact fun H σ hσ => (key H.1 ⟨σ, hσ⟩).mp (H.2 _)
  · intro H
    have h0 : N = 0 := hN.unique ht ((isMonodromy_zero_iff (h := h)).mpr
      (.of_trivial fun σ => H σ σ.2))
    exact ⟨h0, fun σ => (key h0 σ).mpr (H σ σ.2)⟩
end IsMonodromy
end GlobalTheory.WeilDeligne
