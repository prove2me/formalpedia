-- Prove2me | solution 1 for Formalism.L2.Ker.ml_ratio
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T08:12:52.699044+00:00
-- url     : https://prove2.me/submissions/ea5dfdd9-e193-4029-91ff-9facb9d86a38

import Mathlib
import Definitions.hex_2b.hex_6c.Def_Formalism_LocalToGlobal_KernelLattices_MuProd
import Definitions.hex_66.hex_f7.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PenultimateKernelDiamondInvariant
import Definitions.hex_ef.hex_01.Def_Formalism_LocalToGlobal_Columns_ReductionExistsInLatticeStabilizerHolds
import Definitions.hex_ab.hex_cb.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_MlZFacSupport
import Theorems.hex_db.hex_ac.Thm_Formalism_L2_Ker_ml_muOff_gmap
import Theorems.hex_17.hex_1c.Thm_Formalism_L2_Col_BasePi_ne_zero
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
variable {X : Fields} {n : ℕ}
namespace Formalism.L2.Ker
theorem _root_.solution {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} (hsel : IsSel X sel) (SB : Finset (HeightOneSpectrum (𝓞 X.E)))
    (mU : HeightOneSpectrum (𝓞 X.E) → X.Kˣ) (mI : SB → X.E → X.K)
    (hmul : ∀ (P : SB) (a b : X.E), a ≠ 0 → b ≠ 0 → mI P (a * b) = mI P a * mI P b)
    (γ : UF X.E n) (N : Submodule (𝓞 X.E) (Sp X.E n)) (hN : IsSdLat N) (fr : Frs X.E n SB) :
    muInvDet sel SB mU mI (gmap γ.1 N) (fun P => γ.1 * fr P) =
      ((∏ᶠ v, zFac sel SB mU ((LinearEquiv.det γ.1 : X.Eˣ) : X.E) v) * ∏ P : SB, mI P ((LinearEquiv.det γ.1 : X.Eˣ) : X.E)) *
        muInvDet sel SB mU mI N fr := by
  unfold muInvDet
  rw [ml_muOff_gmap hsel SB mU γ.1 N hN]
  have e : ∏ P : SB, mI P ((LinearEquiv.det (γ.1 * fr P) : X.Eˣ) : X.E) =
      (∏ P : SB, mI P ((LinearEquiv.det γ.1 : X.Eˣ) : X.E)) * ∏ P : SB, mI P ((LinearEquiv.det (fr P) : X.Eˣ) : X.E) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun P _ => ?_
    rw [map_mul, Units.val_mul, hmul P _ _ (Units.ne_zero _) (Units.ne_zero _)]
  rw [e]
  ring
end Formalism.L2.Ker
