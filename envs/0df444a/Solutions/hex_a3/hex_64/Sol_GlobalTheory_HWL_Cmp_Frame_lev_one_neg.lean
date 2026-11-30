-- Prove2me | solution 1 for GlobalTheory.HWL.Cmp.Frame.lev_one_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T20:20:40.266367+00:00
-- url     : https://prove2.me/submissions/d5e8f3ed-390e-435b-875d-bc2709b05953

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_3a.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PeriodDiscExtensionTateElement
import Definitions.hex_5d.hex_64.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SeriesTransport
import Definitions.hex_b4.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinsumCoeffOne
import Theorems.hex_cd.hex_be.Thm_GlobalTheory_HWL_Cmp_Frame_coe_a
import Theorems.hex_f0.hex_27.Thm_GlobalTheory_HWL_Cmp_Frame_lev_apply
import Theorems.hex_89.hex_9e.Thm_GlobalTheory_HWL_Cmp_cz_X_pow_mul
import Theorems.hex_4f.hex_d6.Thm_GlobalTheory_HWL_Cmp_cz_neg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.Cmp
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct Matrix
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n s : ℕ}
    {Γ : WGam PD LL O v n s}
variable {R : WSer Γ} {b₀ : LetA O n →+* LL ⊗[Qp] B} {tS zS : BdR}
    {Zl Ai : Type} [CommRing Zl] [CommRing Ai] [Algebra Zl O] [Algebra Zl Ai]
    {RW : Type} [CommRing RW] [Algebra O RW]
    {inclR : (O ⊗[Zl] Ai) →ₐ[O] RW} {φR : RW →ₐ[O] RW} {gR : G → (RW →ₐ[O] RW)} {πA : O ⊗[Zl] Ai}
    {I : WIo R (O ⊗[Zl] Ai) RW inclR φR gR πA} {E : WEt I} {zl : PowerSeries Zl →+* LetA O n}
open GlobalTheory.HWL.Cmp.Frame
variable {Dc : Disc R b₀ tS zS} {Mo : WN E zl} {T T' : LocLat G Qp LL O}
variable (bT : ∀ T : LocLat G Qp LL O, ↥(Mo.N T) →+ T.V ⊗[Qp] B)
namespace GlobalTheory.HWL.Cmp.Frame
theorem _root_.solution (F : Frame Dc Mo T) (i : ZMod n) (x : ↥(Mo.N T)) (k : ℤ) (hk : k < 0) :
    F.lev bT i 1 x k = 0 := by
  rw [lev_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  obtain ⟨f, hf⟩ := Dc.ex_one i (F.a x j) F.w (by
    rw [coe_a, Pi.mul_apply, Pi.pow_apply]
    exact (pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.mpr (Dc.t_zero i)) _).mul_right _)
  rw [hf, cz_X_pow_mul, cz_neg _ hk, zero_smul]
end GlobalTheory.HWL.Cmp.Frame
