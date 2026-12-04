-- Prove2me | solution 1 for GlobalTheory.TwistLG.isInv_twGL_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T09:11:51.957012+00:00
-- url     : https://prove2.me/submissions/9ea3e92d-0469-44d5-9967-97d532e3cd62

import Mathlib
import Definitions.hex_44.hex_87.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_BlockSplitAll
import Definitions.hex_6a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsobaricDiscreteSelfDualStrongMultiplicityOne
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_54.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeightRegularOfExt
import Definitions.hex_ca.hex_eb.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SSAscent
import Definitions.hex_c8.hex_99.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ContMapRepIotaOQ
import Definitions.hex_91.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalInvariantsMatchSemisimple
import Theorems.hex_59.hex_38.Thm_GlobalTheory_TwistLG_twGL_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.RowTie GlobalTheory.SplitRead
noncomputable section
open GlobalTheory GlobalTheory.TwistLG
open Formalism.MainNotions.SumRepresentations.At
variable {Γ : Type} [Group Γ] {k : Type} [Field k] {a : ℕ}
namespace GlobalTheory.TwistLG
theorem _root_.solution (ρ : Γ →* GL (Fin a) k) (χ : Γ →* kˣ) (W : Submodule k (Fin a → k)) :
    IsInv (twGL ρ χ) W ↔ IsInv ρ W := by
  constructor
  · intro h g v hv
    have h1 := W.smul_mem (((χ g)⁻¹ : kˣ) : k) (h g v hv)
    rw [twGL_val, Matrix.smul_mulVec, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      one_smul] at h1
    exact h1
  · intro h g v hv
    rw [twGL_val, Matrix.smul_mulVec]
    exact W.smul_mem _ (h g v hv)
end GlobalTheory.TwistLG
