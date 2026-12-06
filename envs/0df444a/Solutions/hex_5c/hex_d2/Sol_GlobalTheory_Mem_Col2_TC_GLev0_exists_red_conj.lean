-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.TC.GLev0.exists_red_conj
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:32:43.770136+00:00
-- url     : https://prove2.me/submissions/f5f5cd04-dc04-4c69-ba46-6d60f5518a9f

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_fc.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResidueEqZeroIff
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_95.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelTwistPrimesStepZeroCharacterEqOne
import Theorems.hex_67.hex_cc.Thm_GlobalTheory_Mem_Col2_LevRead_IsRed_congr
import Theorems.hex_c0.hex_80.Thm_GlobalTheory_Mem_Col2_LevRead_IsRed_mul
import Theorems.hex_38.hex_6a.Thm_GlobalTheory_Mem_Col2_LevRead_IsRed_unique
import Theorems.hex_66.hex_ae.Thm_GlobalTheory_Mem_Col2_LevRead_exists_isRed
import Theorems.hex_cf.hex_9c.Thm_GlobalTheory_Mem_Col2_LevRead_isRed_one
import Theorems.hex_f2.hex_67.Thm_GlobalTheory_Mem_Col2_TC_GLev0_bc_conj
import Theorems.hex_cc.hex_e9.Thm_GlobalTheory_Mem_Col2_TC_GLev0_valued_conj_le
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.UG.P Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.LevRead Matrix
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.TC.GLev0
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
variable {B : Base} {X : PreX B.toPre}
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {J : Matrix (Fin n) (Fin n) E} {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 F))} {v : HeightOneSpectrum (𝓞 F)}
theorem solution (S : StepLevel F E σ J T f bad) {w : HeightOneSpectrum (𝓞 E)} (hw : w.under (𝓞 F) = v)
    (hL : ∀ y, y ∈ latS (F := F) (v.adicCompletion F) (intV E v) S.Lb ↔ ∀ b, y b ∈ intV E v)
    {k x : GL (Fin n) (AfE F E)} (hk : bc (prV (E := E) v) k = 1) (hx : x ∈ S.U) :
    ∃ A : GL (Fin n) (𝓞 E ⧸ w.asIdeal), IsRed w (k⁻¹ * x⁻¹ * k) A.1 ∧ IsRed w x (A⁻¹).1 := by
  have einv : (k⁻¹ * x⁻¹ * k)⁻¹ = k⁻¹ * x * k := by group
  obtain ⟨A, hA⟩ := exists_isRed (P := w) (x := k⁻¹ * x⁻¹ * k) (valued_conj_le S hw hL hk (inv_mem hx))
    (by rw [einv]; exact valued_conj_le S hw hL hk hx)
  obtain ⟨A', hA'⟩ := exists_isRed (P := w) (x := k⁻¹ * x * k) (valued_conj_le S hw hL hk hx)
    (by rw [← einv, inv_inv]; exact valued_conj_le S hw hL hk (inv_mem hx))
  have h4 := hA'.mul hA
  rw [← einv, inv_mul_cancel] at h4
  have e1 : A' = A⁻¹ := eq_inv_of_mul_eq_one_left (Units.ext (h4.unique isRed_one))
  exact ⟨A, hA, e1 ▸ hA'.congr hw (bc_conj hk x)⟩
