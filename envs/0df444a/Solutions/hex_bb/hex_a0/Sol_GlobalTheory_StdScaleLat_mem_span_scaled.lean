-- Prove2me | solution 1 for GlobalTheory.StdScaleLat.mem_span_scaled
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:05:31.325413+00:00
-- url     : https://prove2.me/submissions/6108e9b9-4a88-4c84-89ff-304e20e21838

import Mathlib
import Definitions.hex_67.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinPart
import Definitions.hex_de.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaledStandardLatticePadicSum
import Theorems.hex_07.hex_ad.Thm_GlobalTheory_HasQExpansion_add
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_da.hex_97.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_smul
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_86.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_smul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul



set_option autoImplicit false
open NumberField ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.LieHt GlobalTheory.LieRead
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.StdScaleLat
namespace GlobalTheory.StdScaleLat
theorem _root_.solution {K : Type} [Field K] [NumberField K] {g : ℕ} (D : ℕ) (v : Fin g → K)
    (hv : v ∈ Submodule.span (𝓞 K) (Set.range fun i : Fin g => (D : K) • (Pi.single i 1 : Fin g → K))) :
    ∀ i, ∃ x : 𝓞 K, v i = (D : K) * (x : K) := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i0, rfl⟩ := hx
    intro i
    by_cases h : i = i0
    · subst h; exact ⟨1, by simp⟩
    · exact ⟨0, by simp [Pi.single_apply, h]⟩
  | zero => intro i; exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    intro i
    obtain ⟨a, ha⟩ := hx i
    obtain ⟨b, hb⟩ := hy i
    exact ⟨a + b, by simp [ha, hb, mul_add]⟩
  | smul r x _ hx =>
    intro i
    obtain ⟨a, ha⟩ := hx i
    exact ⟨r * a, by simp [ha, Algebra.smul_def]; ring⟩
end GlobalTheory.StdScaleLat
