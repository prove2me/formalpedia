-- Prove2me | solution 1 for Formalism.L2.G.RelativeIndexFlags.selfDual_move
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T00:01:43.856382+00:00
-- url     : https://prove2.me/submissions/9cf3f241-8d6b-4aed-b781-9f952d809f3b

import Definitions.hex_6d.hex_12.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PRLocV
import Definitions.hex_f0.hex_50.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_SelfDualPI
import Definitions.hex_c0.hex_2e.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_IntSplitOf
import Definitions.hex_25.hex_c3.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LocIdFr
import Definitions.hex_81.hex_cf.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_LatSOfLocBasis
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_43.hex_28.Thm_Formalism_UG_P_hform_mulVec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.RelativeIndexFlags
open Formalism.BasicNotions Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
variable (v : HeightOneSpectrum (𝓞 F))
variable (σ : E →ₐ[F] E) (J : Matrix (Fin n) (Fin n) E)
variable {σ J}
namespace Formalism.L2.G.RelativeIndexFlags
theorem _root_.solution {Lb Lc : Submodule (𝓞 E) (Fin n → E)} (y : GL (Fin n) (E ⊗[F] v.adicCompletion F))
    (hy : y ∈ UPts σ J (v.adicCompletion F))
    (hyl : ∀ x, x ∈ latS (F := F) (v.adicCompletion F) (intV E v) Lc ↔
      ((y⁻¹ : GL (Fin n) (E ⊗[F] v.adicCompletion F)) : Matrix (Fin n) (Fin n) (E ⊗[F] v.adicCompletion F)) *ᵥ x ∈
        latS (F := F) (v.adicCompletion F) (intV E v) Lb)
    (h : SelfDualAt σ J v Lb) : SelfDualAt σ J v Lc := by
  have hyU : cT (sigR σ (v.adicCompletion F)) (y : Matrix (Fin n) (Fin n) (E ⊗[F] v.adicCompletion F)) *
      J.map (inclE (F := F) (v.adicCompletion F)) * (y : Matrix (Fin n) (Fin n) (E ⊗[F] v.adicCompletion F)) =
      J.map (inclE (F := F) (v.adicCompletion F)) := hy
  have key : ∀ z x : Fin n → E ⊗[F] v.adicCompletion F,
      hform (sigR σ (v.adicCompletion F)) (J.map (inclE (F := F) (v.adicCompletion F))) z
        (((y⁻¹ : GL (Fin n) (E ⊗[F] v.adicCompletion F)) : Matrix (Fin n) (Fin n) (E ⊗[F] v.adicCompletion F)) *ᵥ x) =
      hform (sigR σ (v.adicCompletion F)) (J.map (inclE (F := F) (v.adicCompletion F)))
        ((y : Matrix (Fin n) (Fin n) (E ⊗[F] v.adicCompletion F)) *ᵥ z) x := by
    intro z x
    have e := Formalism.UG.P.hform_mulVec (sigR σ (v.adicCompletion F)) (J.map (inclE (F := F) (v.adicCompletion F)))
      (y : Matrix (Fin n) (Fin n) (E ⊗[F] v.adicCompletion F)) z
      (((y⁻¹ : GL (Fin n) (E ⊗[F] v.adicCompletion F)) : Matrix (Fin n) (Fin n) (E ⊗[F] v.adicCompletion F)) *ᵥ x)
    rw [hyU, Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec] at e
    exact e.symm
  intro x
  have h0 := (hyl x).trans (h _)
  refine h0.trans ⟨fun H z hz => ?_, fun H z hz => ?_⟩
  · have h1 := H _ ((hyl z).1 hz)
    rw [key, Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec] at h1
    exact h1
  · rw [key]
    refine H _ ((hyl _).2 ?_)
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
    exact hz
end Formalism.L2.G.RelativeIndexFlags
