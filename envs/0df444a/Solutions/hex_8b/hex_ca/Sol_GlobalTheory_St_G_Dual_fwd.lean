-- Prove2me | solution 1 for GlobalTheory.St.G.Dual.fwd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T04:41:59.558372+00:00
-- url     : https://prove2.me/submissions/77516988-0bee-40e8-b400-ded8395a2be0

import Mathlib
import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SelfDualAt
import Definitions.hex_b8.hex_3f.Def_Formalism_LocalToGlobal_HermitianForms_TiedStep
import Definitions.hex_d8.hex_b4.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SelfDualLoc
import Definitions.hex_88.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemAdelicSpanOfLatticeIffForallPlaceStatement
import Definitions.hex_58.hex_59.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DualLatticeLocalCharacterization
import Theorems.hex_d7.hex_89.Thm_GlobalTheory_St_G_Dual_add_right
import Theorems.hex_0e.hex_d7.Thm_GlobalTheory_St_G_Dual_smul_right
import Theorems.hex_f5.hex_f6.Thm_GlobalTheory_St_G_Dual_zero_right
import Theorems.hex_42.hex_3f.Thm_GlobalTheory_St_G_Dual_hR_incl
import Theorems.hex_b7.hex_9c.Thm_GlobalTheory_St_G_Dual_mem_dualL
import Theorems.hex_6f.hex_ce.Thm_GlobalTheory_St_G_Dual_test_gen
import Theorems.hex_5e.hex_30.Thm_GlobalTheory_LatticeStabLocal_IsComb_add
import Theorems.hex_dd.hex_cd.Thm_GlobalTheory_LatticeStabLocal_IsComb_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms NumberField IsDedekindDomain Matrix GlobalTheory.St.G
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.St GlobalTheory.St.G GlobalTheory.St.G.Dual
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
  (σ : E →ₐ[F] E) (J : Matrix (Fin n) (Fin n) E)
namespace GlobalTheory.St.G.Dual
theorem _root_.solution (R : Type) [CommRing R] [Algebra F R] (S : Subring R) (L : Submodule (𝓞 E) (Fin n → E))
    (y : Fin n → E ⊗[F] R) (hy : y ∈ latS (F := F) R (tensInt (F := F) R (intOE E) S) (dualL σ J L)) :
    ∀ z ∈ latS (F := F) R (tensInt (F := F) R (intOE E) S) L, hR σ J R z y ∈ tensInt (F := F) R (intOE E) S := by
  apply test_gen
  intro a ha
  change y ∈ Submodule.span _ _ at hy
  induction hy using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨b, hb, rfl⟩ := hw
    rw [hR_incl]
    exact Subring.subset_closure (Or.inl ⟨⟨_, (mem_dualL σ J L b).1 hb a ha⟩, rfl⟩)
  | zero => unfold hR; rw [zero_right]; exact zero_mem _
  | add w w' _ _ h1 h2 => unfold hR at h1 h2 ⊢; rw [add_right]; exact add_mem h1 h2
  | smul c w _ h1 =>
    unfold hR at h1 ⊢
    rw [Subring.smul_def, smul_right]
    exact mul_mem c.2 h1
end GlobalTheory.St.G.Dual
