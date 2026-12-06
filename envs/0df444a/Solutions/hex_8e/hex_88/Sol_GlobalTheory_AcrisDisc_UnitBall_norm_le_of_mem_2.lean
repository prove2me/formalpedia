-- Prove2me | solution 2 for GlobalTheory.AcrisDisc.UnitBall.norm_le_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T19:47:23.037571+00:00
-- url     : https://prove2.me/submissions/621201ca-7b06-4867-b292-6f29aa078514

import Mathlib
import Definitions.hex_09.hex_e9.Def_Development_AbelianVarietyTheory_CrystallinePeriods_AdicMaps
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_ad.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinSeedDiscNormBoundsStatement
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_e5.hex_04.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAcrisRingHomBounded
import Theorems.hex_2d.hex_09.Thm_GlobalTheory_AcrisDisc_UnitBall_norm_le_one_of_mem
import Theorems.hex_43.hex_25.Thm_GlobalTheory_AcrisDisc_UnitBall_norm_pow_mul
import Theorems.hex_f9.hex_81.Thm_GlobalTheory_AcrisDisc_UnitBall_mem_smul_top_iff
import Theorems.hex_af.hex_94.Thm_GlobalTheory_AcrisDisc_UnitBall_inv_pow_pos
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP GlobalTheory.MemLoc
open scoped Formalism.Per NNReal
noncomputable section
open GlobalTheory GlobalTheory.AcrisDisc
variable {l : ℕ} [hl : Fact l.Prime] {A : Type} [CommRing A] {u : A} {ρ : ℝ≥0}
open GlobalTheory.AcrisDisc.UnitBall
open Filter Topology
namespace GlobalTheory.AcrisDisc.UnitBall
theorem _root_.solution (hmul : ∀ y : Disc l u ρ, ‖(l : Disc l u ρ) * y‖ = (l : ℝ)⁻¹ * ‖y‖) (n : ℕ)
    (x : unitBall l u ρ)
    (hx : x ∈ (Ideal.span {((l : ℕ) : unitBall l u ρ)}) ^ n • (⊤ : Submodule (unitBall l u ρ) (unitBall l u ρ))) :
    ‖(x : Disc l u ρ)‖ ≤ ((l : ℝ)⁻¹) ^ n := by
  obtain ⟨a, rfl⟩ := (mem_smul_top_iff n x).1 hx
  have e : ((a * ((l : ℕ) : unitBall l u ρ) ^ n : unitBall l u ρ) : Disc l u ρ) =
      (l : Disc l u ρ) ^ n * (a : Disc l u ρ) := by
    push_cast; ring
  rw [e, norm_pow_mul hmul]
  calc ((l : ℝ)⁻¹) ^ n * ‖(a : Disc l u ρ)‖ ≤ ((l : ℝ)⁻¹) ^ n * 1 :=
        mul_le_mul_of_nonneg_left (norm_le_one_of_mem a) (inv_pow_pos n).le
    _ = _ := mul_one _
end GlobalTheory.AcrisDisc.UnitBall
