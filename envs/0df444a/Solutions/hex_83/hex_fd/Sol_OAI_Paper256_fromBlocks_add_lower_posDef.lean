-- Prove2me | solution 1 for OAI.Paper256.fromBlocks_add_lower_posDef
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-10-15T20:21:20.829905+00:00
-- url     : https://prove2.me/submissions/2346252e-1ba8-4b38-86fb-1788150a6c62

-- Generated from openai/math@1581d4c lean/OAI/Analysis/HyperbolicCones/StrictBlock.lean:L23-L56
-- (upload_full_project.md Phase 4): solution for node OAI.Paper256.fromBlocks_add_lower_posDef. The node keeps its source
-- declaration (inside its namespace, so name resolution is unchanged) next to the proof-only
-- helpers it needs; the top-level `theorem solution` has its type (`type_of%`) and is proved by it.
import Mathlib
import Definitions.hex_41.hex_a9.Def_HyperbolicCones
import Definitions.hex_62.hex_c7.Def_OAI_Analysis_HyperbolicCones_Model
import Definitions.hex_e1.hex_12.Def_OAI_Analysis_HyperbolicCones_MatrixBasic
import Definitions.hex_7c.hex_b8.Def_OAI_Analysis_HyperbolicCones_MatrixLinear
import Definitions.hex_34.hex_75.Def_OAI_Analysis_HyperbolicCones_PencilConjugation
import Definitions.hex_29.hex_4d.Def_OAI_Analysis_HyperbolicCones_PencilBlocks
import Definitions.hex_b3.hex_f5.Def_OAI_Analysis_HyperbolicCones_RawBlocks
import Definitions.hex_a2.hex_4b.Def_OAI_Analysis_HyperbolicCones_KernelSpectrum
import Definitions.hex_a8.hex_8b.Def_OAI_Analysis_HyperbolicCones_PencilTopology
import Definitions.hex_db.hex_eb.Def_OAI_Analysis_HyperbolicCones_SplitBasic
import Definitions.hex_67.hex_0d.Def_OAI_Analysis_HyperbolicCones_SplitFrame
import Definitions.hex_18.hex_53.Def_OAI_Analysis_HyperbolicCones_CongruenceMaps
import Definitions.hex_d6.hex_14.Def_OAI_Analysis_HyperbolicCones_BlockNormalization
import Definitions.hex_87.hex_0f.Def_OAI_Analysis_HyperbolicCones_BlockReduction
import Definitions.hex_a9.hex_34.Def_OAI_Analysis_HyperbolicCones_ScalingAlgebra
import Definitions.hex_cc.hex_fb.Def_OAI_Analysis_HyperbolicCones_FiniteTopology
import Definitions.hex_8e.hex_9d.Def_OAI_Analysis_HyperbolicCones_PencilLimit

-- ---- from OAI.Analysis.HyperbolicCones.StrictBlock ----
namespace OAI

noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator

universe u v

namespace Paper256

theorem fromBlocks_quadratic {ι : Type u} {κ : Type v} [Fintype ι] [Fintype κ]
    (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (C : Matrix κ ι ℝ) (D : Matrix κ κ ℝ)
    (u : ι → ℝ) (v : κ → ℝ) :
    Sum.elim u v ⬝ᵥ (Matrix.fromBlocks A B C D *ᵥ Sum.elim u v) =
      u ⬝ᵥ (A *ᵥ u) + u ⬝ᵥ (B *ᵥ v) + v ⬝ᵥ (C *ᵥ u) + v ⬝ᵥ (D *ᵥ v) := by
  simp [Matrix.fromBlocks_mulVec, sumElim_dotProduct_sumElim,
    dotProduct_add, Function.comp_def]
  ring

theorem fromBlocks_add_lower_posDef {a c : ℕ} (A : Sym a) (E : Sym c)
    (B : Matrix (Fin a) (Fin c) ℝ) (hA : (A : Mat a ℝ).PosDef)
    (hM : (Matrix.fromBlocks (A : Mat a ℝ) B Bᵀ (E : Mat c ℝ)).PosSemidef)
    (δ : ℝ) (hδ : 0 < δ) :
    (Matrix.fromBlocks (A : Mat a ℝ) B Bᵀ ((E : Mat c ℝ) + δ • 1)).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.IsHermitian.fromBlocks A.property (by simp)
      (E.property.add (Matrix.PosDef.one.smul hδ).isHermitian))
  intro w hw
  let u := w ∘ Sum.inl
  let v := w ∘ Sum.inr
  have hsplit : w = Sum.elim u v := by ext (i | i) <;> rfl
  have hbase := hM.dotProduct_mulVec_nonneg w
  rw [hsplit] at hbase ⊢
  simp only [star_trivial] at hbase ⊢
  by_cases hv : v = 0
  · have hu : u ≠ 0 := by
      intro hu
      apply hw
      rw [hsplit, hu, hv]
      ext (i | i) <;> rfl
    have hp := hA.dotProduct_mulVec_pos hu
    simpa only [fromBlocks_quadratic, hv, mulVec_zero, dotProduct_zero,
      zero_dotProduct, add_zero, star_trivial] using hp
  · have hp := (Matrix.PosDef.one.smul hδ : (δ • (1 : Mat c ℝ)).PosDef).dotProduct_mulVec_pos hv
    have hq :
        Sum.elim u v ⬝ᵥ
          (Matrix.fromBlocks (A : Mat a ℝ) B Bᵀ ((E : Mat c ℝ) + δ • 1) *ᵥ Sum.elim u v) =
        Sum.elim u v ⬝ᵥ (Matrix.fromBlocks (A : Mat a ℝ) B Bᵀ (E : Mat c ℝ) *ᵥ Sum.elim u v) +
          v ⬝ᵥ ((δ • (1 : Mat c ℝ)) *ᵥ v) := by
      rw [fromBlocks_quadratic, fromBlocks_quadratic, add_mulVec, dotProduct_add]
      ring
    rw [hq]
    exact add_pos_of_nonneg_of_pos hbase (by simpa only [star_trivial] using hp)

end Paper256

end

end OAI

-- ---- platform node ----
open OAI OAI.Paper256
open Matrix
open scoped Matrix.Norms.L2Operator


theorem solution : type_of% @_root_.OAI.Paper256.fromBlocks_add_lower_posDef := @_root_.OAI.Paper256.fromBlocks_add_lower_posDef
