-- Prove2me | solution 1 for Formalism.MainNotions.N.Pv.LocalLengthBound.rk_mulVB_FilCris
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T11:04:42.92592+00:00
-- url     : https://prove2.me/submissions/673cb78e-874b-43d9-8649-e6481e592557

import Mathlib
import Definitions.hex_b9.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingInputs
import Definitions.hex_fe.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_RkMultVOfNotJump
import Definitions.hex_06.hex_90.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_RkMulVBFilCris
import Theorems.hex_26.hex_68.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_rk_mulVB_Dcris
import Theorems.hex_5f.hex_f4.Thm_P2M_Formalism_MainNotions_N_Pv_LocalLengthBound_rk__V_mul_f46536283e2c
import Theorems.hex_7e.hex_29.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_rk_mulVdR_FilV

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Pv Formalism.MainNotions.N.Pv.LocalLengthBound
open Formalism.WeaklyAdmissibleFiltrations Module TensorProduct
variable {G : Type} [Group G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
    (ρ : Representation LL G V)
namespace Formalism.MainNotions.N.Pv.LocalLengthBound
theorem _root_.solution (c : K₀) (a : ℤ) {x : V ⊗[Qp] B} (hx : x ∈ FilCris PD ρ a) :
    mulVB (K₀ := K₀) (B := B) (V := V) (LL := LL) c x ∈ FilCris PD ρ a := by
  obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 hx
  refine Submodule.mem_inf.2 ⟨rk_mulVB_Dcris PD ρ c h1, ?_⟩
  rw [Submodule.mem_comap] at h2 ⊢
  rw [rk_ιV_mul]
  exact rk_mulVdR_FilV PD _ a h2
end Formalism.MainNotions.N.Pv.LocalLengthBound
