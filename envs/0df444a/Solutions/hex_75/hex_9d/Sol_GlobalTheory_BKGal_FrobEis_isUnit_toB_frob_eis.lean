-- Prove2me | solution 1 for GlobalTheory.BKGal.FrobEis.isUnit_toB_frob_eis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T11:30:03.480176+00:00
-- url     : https://prove2.me/submissions/ea843f99-d8f0-46b0-8a9c-d8898180dfc2

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_dc.hex_89.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUnitToBFrobEis
import Theorems.hex_83.hex_3c.Thm_GlobalTheory_BKGal_FrobEis_isUnit_teich_pow_add
import Theorems.hex_b5.hex_d8.Thm_GlobalTheory_BKReal_frobOA_tmul
import Theorems.hex_cc.hex_a4.Thm_GlobalTheory_Decompl_Near_pow_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
open GlobalTheory GlobalTheory.BKGal GlobalTheory.BKGal.FrobEis
variable {l : ℕ} [hl : Fact l.Prime]
namespace GlobalTheory.BKGal.FrobEis
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (a e : ℕ) [NeZero a] [NeZero e] (O : Type) [CommRing O]
    [Algebra ℤ_[l] O] [Module.Free ℤ_[l] O] [Module.Finite ℤ_[l] O] (ϖ : PiSys l e),
    IsUnit (toB l O (frobOA l O (1 ⊗ₜ ϖ.ev a (eis l a e)))) := by
  intro l _ a e _ _ O _ _ _ _ ϖ
  have hE : WittVector.frobenius (ϖ.ev a (eis l a e)) = ϖ.teich ^ (e * l) + l := by
    rw [← ϖ.ev_frobS a, eis, map_add, map_pow, frobS_X, map_natCast, map_add, map_pow, map_pow, PiSys.ev_X,
      map_natCast, ← pow_mul, mul_comm l e]
  have h : toB l O (frobOA l O (1 ⊗ₜ ϖ.ev a (eis l a e))) =
      (Algebra.TensorProduct.includeRight : Per.Bcris l →ₐ[ℤ_[l]] OB l O)
        (acrisToBcris l (ainfToAcris l (ϖ.teich ^ (e * l) + l))) := by
    rw [frobOA_tmul, hE]; rfl
  rw [h]
  exact (isUnit_teich_pow_add ϖ).map _
end GlobalTheory.BKGal.FrobEis
