-- Prove2me | solution 1 for GlobalTheory.ThK.Bot.intMat_kgl_mul_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T16:08:54.835499+00:00
-- url     : https://prove2.me/submissions/82bd3206-8cb2-49cd-9c57-e6b05f5777bd

import Mathlib
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaOn
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorIntMMemSB
import Definitions.hex_07.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SphericalFunctionLatticeSupport
import Theorems.hex_0d.hex_2f.Thm_GlobalTheory_ThK_Bot_intMat_mul
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_mul
attribute [local simp] GlobalTheory.LFun.val_one



set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling GlobalTheory.ThK.Bot
open Formalism.L2.Host (aboveF)
open Formalism.UG (IsUnifV qV)
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Bot
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n d : ℕ}
namespace GlobalTheory.ThK.Bot
theorem _root_.solution {k : GL (Fin n) (Fv F v)} (hk : k ∈ KGL v n) (M : Matrix (Fin n) (Fin d) (Fv F v)) :
    (∀ i j, (k.1 * M) i j ∈ v.adicCompletionIntegers F) ↔ ∀ i j, M i j ∈ v.adicCompletionIntegers F := by
  obtain ⟨h1, h2⟩ := mem_GLint_iff.1 hk
  refine ⟨fun h => ?_, fun h => intMat_mul h1 h⟩
  have e : M = (k⁻¹).1 * (k.1 * M) := by
    rw [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
  rw [e]
  exact intMat_mul h2 h
end GlobalTheory.ThK.Bot
