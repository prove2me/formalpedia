-- Prove2me | solution 1 for P2M_GlobalTheory_ClassFin_EmbHom_emb_adjugate__360879f993ab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T17:15:35.057886+00:00
-- url     : https://prove2.me/submissions/7b7eb445-0324-419b-8af1-e1f6e8b13a75

import Mathlib
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_bf.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_GlFreeAlgebraToSpecialLinearEmbInjectiveHom
import Theorems.hex_7f.hex_df.Thm_P2M_GlobalTheory_ClassFin_EmbHom_emb_one__a913554bc9ae
import Theorems.hex_2e.hex_b7.Thm_P2M_GlobalTheory_ClassFin_EmbHom_emb_mul__2a68c93d307a
import Theorems.hex_f6.hex_5f.Thm_P2M_GlobalTheory_ClassFin_EmbHom_emb_det__3b3850df23da

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
open GlobalTheory GlobalTheory.ClassFin GlobalTheory.ClassFin.EmbHom
variable {R A β κ : Type} [CommRing R] [CommRing A] [Algebra R A] [Fintype β] [DecidableEq β]
  [Fintype κ] [DecidableEq κ] (b : Module.Basis β R A)
namespace GlobalTheory.ClassFin.EmbHom
theorem _root_.solution (g : GL κ A) : (emb b g).adjugate = emb b g⁻¹ := by
  have h1 : emb b g * emb b g⁻¹ = 1 := by rw [← emb_mul', mul_inv_cancel, emb_one']
  calc (emb b g).adjugate = (emb b g).adjugate * (emb b g * emb b g⁻¹) := by rw [h1, Matrix.mul_one]
    _ = emb b g⁻¹ := by
      rw [← Matrix.mul_assoc, Matrix.adjugate_mul, emb_det', one_smul, Matrix.one_mul]
end GlobalTheory.ClassFin.EmbHom
