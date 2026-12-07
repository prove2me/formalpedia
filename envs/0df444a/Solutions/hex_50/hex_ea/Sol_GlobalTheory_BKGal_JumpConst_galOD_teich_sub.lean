-- Prove2me | solution 1 for GlobalTheory.BKGal.JumpConst.galOD_teich_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T11:29:27.520026+00:00
-- url     : https://prove2.me/submissions/d0a9bab9-a0aa-47aa-834b-7b34abb6c537

import Mathlib
import Definitions.hex_33.hex_13.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZAEqAlgebraMapPt
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_16.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffDeRhamPlusActionConstantsGaloisComm
import Theorems.hex_e3.hex_09.Thm_GlobalTheory_BKGal_JumpConst_galOD_tmul
import Theorems.hex_9f.hex_0e.Thm_GlobalTheory_BKGal_JumpConst_iAl_E
import Theorems.hex_63.hex_44.Thm_GlobalTheory_BKGal_JumpConst_dvd_mu
import Theorems.hex_03.hex_cd.Thm_GlobalTheory_BKGal_JumpConst_one_tmul_mul
import Theorems.hex_4e.hex_11.Thm_GlobalTheory_BKReal_PiSys_gal_teich
import Theorems.hex_45.hex_6a.Thm_P2M_GlobalTheory_MemLoc_ActLaws__Dp_aDp_4340eec913bf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.BKGal GlobalTheory.BKGal.JumpConst
variable {l : ℕ} [hl : Fact l.Prime]
variable (O : Type) [CommRing O] [Algebra ℤ_[l] O]
variable {O}
variable {O : Type} [CommRing O] [Algebra ℤ_[l] O] [Module.Free ℤ_[l] O] [Module.Finite ℤ_[l] O]
  {e : ℕ} [NeZero e] (K : Type) [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K]
  [NormedAlgebra ℚ_[l] K] [CompleteSpace K] (ϖ : PiSys l e)
namespace GlobalTheory.BKGal.JumpConst
theorem _root_.solution {g : GQ l} (hg : g (ϖ.seq 0) = ϖ.seq 0) :
    galOD O g (1 ⊗ₜ GlobalTheory.MemLoc.aDp l ϖ.teich) - 1 ⊗ₜ GlobalTheory.MemLoc.aDp l ϖ.teich ∈
      Ideal.span {ϖ.iAl O K (EIn l e _)} := by
  obtain ⟨d, hd⟩ := dvd_mu ϖ hg
  rw [galOD_tmul, σDp_aDp, ϖ.gal_teich, hd, add_mul, one_mul, map_add, tmul_add, add_sub_cancel_left, mul_assoc,
    map_mul, one_tmul_mul, iAl_E]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
end GlobalTheory.BKGal.JumpConst
