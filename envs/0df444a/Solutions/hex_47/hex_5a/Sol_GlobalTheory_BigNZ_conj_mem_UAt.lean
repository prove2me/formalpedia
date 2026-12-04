-- Prove2me | solution 1 for GlobalTheory.BigNZ.conj_mem_UAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T14:06:16.604314+00:00
-- url     : https://prove2.me/submissions/9a5832bb-1cdd-4474-98ca-de9c1b6e9bf5

import Mathlib
import Definitions.hex_69.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLagrModelOfIsLin
import Definitions.hex_52.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasCompactSupportFinprodSchwartzBruhatFiniteAdel
import Definitions.hex_b4.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyConstantFinprodSchwartzBruhatFiniteAdel
import Definitions.hex_4d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFactorPureTensorComponentAtPlace
import Definitions.hex_5e.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsINeZeroKind
import Theorems.hex_89.hex_86.Thm_Formalism_L2_Col_sub_mul
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BigNZ
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField MeasureTheory Filter Topology
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped TensorProduct Classical
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {n d : ℕ} {X : Spc F E n} {Y : Spc F E d} {M : Model σ X Y} {ψ : AddChar (AF F) ℂ}
namespace GlobalTheory.BigNZ
theorem _root_.solution {R : Type} [Zero R] {ev : AF F → R} {k : UA σ Y.J} (hk : k ∈ UAt σ Y ev) (g : UA σ Y.J) :
    g⁻¹ * k * g ∈ UAt σ Y ev := by
  intro u hu
  have e : mat (g⁻¹ * k * g) - 1 = mat g⁻¹ * (mat k - 1) * mat g := by
    have : mat g⁻¹ * mat g = 1 := Units.inv_mul g.1
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, this]
    rfl
  rw [e, ← Matrix.smul_mul, ← Matrix.mul_smul, hk u hu, Matrix.mul_zero, Matrix.zero_mul]
end GlobalTheory.BigNZ
