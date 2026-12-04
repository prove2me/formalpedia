-- Prove2me | solution 1 for GlobalTheory.Mem.LiftForms.lvlOp_lE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T23:12:58.421428+00:00
-- url     : https://prove2.me/submissions/27962182-852e-412f-aeba-ac28c70c0571

import Mathlib
import Definitions.hex_b8.hex_67.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PlaceCharacterEqReferenceIff
import Definitions.hex_a6.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClassPresExtMemExtBijIsom
import Definitions.hex_15.hex_69.Def_Formalism_LocalRingCardinality_DataIdx
import Definitions.hex_5e.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpanRangeMulVec
import Theorems.hex_f5.hex_c3.Thm_GlobalTheory_Mem_LiftForms_lvlE_lvlOp
import Theorems.hex_56.hex_f1.Thm_GlobalTheory_Mem_LiftForms_lvlE_lE
import Theorems.hex_bd.hex_62.Thm_GlobalTheory_Mem_LiftForms_range_vE
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_9c.hex_d6.Thm_Formalism_L2_DIV_BlockDat_lf_lvlE_inj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_d2.hex_b9.Thm_Formalism_L2_DIV_group_action_matrix_hom
import Theorems.hex_50.hex_c1.Thm_Formalism_L2_DIV_idempotent_spec
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH NumberField IsDedekindDomain Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.DivisionValues
open scoped InnerProductSpace Matrix
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.LiftForms
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 : Type}
  {B : BlockDat K G Pl0} {ℓ : Lvl K G} {Z : Submodule K B.S.Forms} {v0 : InfinitePlace K} {s : ℕ}
namespace GlobalTheory.Mem.LiftForms
theorem _root_.solution (h : BlockHyp B ℓ v0 s) (z : Fin (B.dZ ℓ Z) → K) :
    B.S.lvlOp B.r ℓ.P ℓ.ψ (idemOf ℓ.X) *ᵥ (B.lE ℓ Z *ᵥ z) = B.lE ℓ Z *ᵥ z := by
  apply BlockDat.lf_lvlE_inj
  show B.S.lvlE B.r ℓ.P ℓ.ψ *ᵥ _ = B.S.lvlE B.r ℓ.P ℓ.ψ *ᵥ _
  rw [lvlE_lvlOp h, lvlE_lE h]
  have hm : B.vE ℓ *ᵥ (B.zE ℓ Z *ᵥ z) ∈ LinearMap.range (B.vE ℓ).mulVecLin := ⟨_, rfl⟩
  rw [range_vE h] at hm
  obtain ⟨⟨u, hu⟩, -⟩ := hm
  rw [← hu, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← (group_action_matrix_hom K B.S G B.r).2,
    (idempotent_spec K v0 h.conj G ℓ.X h.irr).1.idem]
end GlobalTheory.Mem.LiftForms
