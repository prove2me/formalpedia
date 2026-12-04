-- Prove2me | solution 1 for GlobalTheory.LevelHecke.locExt_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T11:39:10.79582+00:00
-- url     : https://prove2.me/submissions/b13f09fe-193f-431e-b8c2-7ee9e40eca36

import Mathlib
import Definitions.hex_34.hex_27.Def_Formalism_LocalToGlobal_GroupLattices_DownNaturalLevelZero
import Definitions.hex_6d.hex_12.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PRLocV
import Definitions.hex_cf.hex_79.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocBases
import Definitions.hex_6e.hex_99.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLcInt
import Definitions.hex_36.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GlESymmApply
import Theorems.hex_bf.hex_3d.Thm_GlobalTheory_LevelHecke_mem_loc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LevelHecke
open Formalism.BasicNotions Formalism.L2.Forms Formalism.UG Formalism.L2.GlobalTheoryTheory.LocalLatticeBases NumberField IsDedekindDomain Matrix Classical
open scoped TensorProduct
variable {R V k : Type} [CommRing R] [AddCommGroup V] [Module R V] [Field k]
variable {W : Type} [AddCommGroup W] [Module k W]
namespace GlobalTheory.LevelHecke
theorem _root_.solution (res : R →+* k) (M : Submodule R V) (pr : M →+ W) (hs : ∀ (a : R) z, pr (a • z) = res a • pr z)
    (x : V) (hx : x ∈ loc res M) (a : R) (h : a • x ∈ M) : pr ⟨a • x, h⟩ = res a • locExt res M pr x := by
  have h0 := (mem_loc res M x).1 hx
  unfold locExt
  rw [dif_pos h0]
  have h1 := h0.choose_spec
  have e : h0.choose • (⟨a • x, h⟩ : M) = a • ⟨_, h1.2⟩ := Subtype.ext (smul_comm _ _ _)
  have := congrArg pr e
  rw [hs, hs] at this
  rw [smul_comm, ← this, smul_smul, inv_mul_cancel₀ h1.1, one_smul]
end GlobalTheory.LevelHecke
