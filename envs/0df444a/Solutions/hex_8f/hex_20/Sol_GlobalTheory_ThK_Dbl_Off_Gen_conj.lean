-- Prove2me | solution 1 for GlobalTheory.ThK.Dbl.Off.Gen.conj
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:26:47.249995+00:00
-- url     : https://prove2.me/submissions/f3f33030-c77c-4eb7-ae88-3a8096dd2d02

import Definitions.hex_7a.hex_b4.Def_Development_WeilBound_ThetaLifts_LatticeBasics_OffOpenAlt
import Definitions.hex_41.hex_70.Def_Development_WeilBound_ThetaLifts_LatticeBasics_UnfoldB
import Definitions.hex_7e.hex_42.Def_Development_WeilBound_ThetaLifts_LatticeBasics_OffOpen
import Theorems.hex_63.hex_ca.Thm_GlobalTheory_ThK_Dbl_Off_form_mul
import Theorems.hex_c4.hex_c0.Thm_GlobalTheory_ThK_Dbl_Off_incM_one
import Theorems.hex_36.hex_34.Thm_GlobalTheory_ThK_Dbl_Off_incV_mul
import Theorems.hex_1a.hex_0b.Thm_GlobalTheory_ThK_Dbl_Off_mem_span
import Theorems.hex_48.hex_93.Thm_GlobalTheory_ThK_Dbl_incM_conj
import Theorems.hex_0d.hex_38.Thm_GlobalTheory_ThK_Dbl_incM_inj
import Theorems.hex_5b.hex_8f.Thm_GlobalTheory_ThK_Dbl_incM_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Matrix PositivityTheory.ThKEnd
open GlobalTheory.ThK.Dbl.Off
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ} {Y : Spc F E n}
variable {C : Matrix (Fin n) (Fin n) E} {m : UA σ Y.J}
theorem solution (h : Gen C m) {δ : UA σ Y.J} {d d' : Matrix (Fin n) (Fin n) E} (hd : mat δ = incM F d) (hd' : mat δ⁻¹ = incM F d')
    {T T' : Matrix (Fin n) (Fin n) E} (hT : d * C = C * T) (hT' : d' * C = C * T') : Gen C (δ * m * δ⁻¹) := by
  have e : ∀ z, mat (δ * m * δ⁻¹) *ᵥ incV F z = mat δ *ᵥ (mat m *ᵥ incV F (d' *ᵥ z)) := fun z => by
    rw [incV_mul, ← hd', mulVec_mulVec, mulVec_mulVec]; rfl
  have e' : ∀ z, mat δ *ᵥ incV F (d' *ᵥ z) = incV F z := fun z => by
    rw [incV_mul, ← hd', mulVec_mulVec, show mat δ * mat δ⁻¹ = 1 from δ.1.mul_inv, one_mulVec]
  refine ⟨?_, fun z hz => ?_⟩
  · rintro _ ⟨v, rfl⟩
    rw [e, h.1 _ ⟨T' *ᵥ v, by simp [hT']⟩, e']
  · have u : dᵀ * Y.J * d.map σ = Y.J := incM_inj (F := F) (by
      rw [incM_mul, incM_mul, ← incM_conj, show incM F dᵀ = (incM F d)ᵀ from rfl, ← hd]; exact δ.2)
    have dd : d * d' = 1 := incM_inj (F := F) (by rw [incM_mul, ← hd, ← hd', incM_one]; exact δ.1.mul_inv)
    obtain ⟨x, hx⟩ := mem_span.1 (h.2 (d' *ᵥ z) (by
      rintro _ ⟨v, rfl⟩
      rw [← hz _ ⟨T *ᵥ v, rfl⟩, ← u, ← form_mul, mulVec_mulVec, dd, one_mulVec, u]; simp [hT]))
    refine mem_span.2 ⟨incM F T *ᵥ x, ?_⟩
    rw [e, ← e' z, ← mulVec_sub, ← hx, hd, mulVec_mulVec, mulVec_mulVec, ← incM_mul, ← incM_mul, hT]
