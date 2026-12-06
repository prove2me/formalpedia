-- Prove2me | solution 1 for GlobalTheory.SgGlob.LocModel.exists_haar_split
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:28:17.493365+00:00
-- url     : https://prove2.me/submissions/90a0e760-cd67-4037-a0a9-86b10c5186b6

import Mathlib
import Definitions.hex_6e.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PsiEDef
import Definitions.hex_b0.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsContinuousPadic
import Definitions.hex_26.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIrreducible
import Definitions.hex_03.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NegOneNormFromCmFieldFiniteAdeles
import Definitions.hex_e8.hex_21.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsHaarSplit
import Theorems.hex_a5.hex_2c.Thm_GlobalTheory_SgGlob_LocModel_exists_haar
import Theorems.hex_22.hex_5e.Thm_GlobalTheory_SgGlob_LocModel_mem_R_split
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
noncomputable section
open ValuativeRel IsDedekindDomain NumberField Formalism.MainNotions.S.Loc MeasureTheory
open GlobalTheory GlobalTheory.SgGlob GlobalTheory.SgGlob.LocModel
variable {K B : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [CommRing B] [Algebra K B] [TopologicalSpace B] [IsModuleTopology K B]
theorem solution [MeasurableSpace B] [BorelSpace B] (L : LocE K B) (G : SplitG L) :
    ∃ μ : Measure B, (Model.mk L (some G) μ).HaarOK := by
  have hq0 : (G.q : K) ≠ 0 := fun e => G.q_irr.ne_zero (Subtype.ext e)
  let c : (K × K) ≃ₗ[K] K × K :=
    { toFun := fun z => (z.1, (z.1 - z.2) / G.q)
      invFun := fun z => (z.1, z.1 - G.q * z.2)
      map_add' := fun z w => by ext <;> simp; ring
      map_smul' := fun a z => by ext <;> simp; ring
      left_inv := fun z => by ext <;> simp; field_simp; ring
      right_inv := fun z => by ext <;> simp; field_simp }
  obtain ⟨μ, h1, h2, h3⟩ := exists_haar (G.e.toLinearEquiv.trans c) ((Model.mk L (some G) 0).R : Set B)
    (fun x => mem_R_split L G 0 x)
  exact ⟨μ, h1, h2, h3⟩
