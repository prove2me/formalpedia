-- Prove2me | solution 1 for GlobalTheory.HWL.Rational.closed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T18:36:50.623824+00:00
-- url     : https://prove2.me/submissions/9ebaccfd-fa6f-403f-a07a-a424795cd926

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_6f.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PadicClosed
import Definitions.hex_41.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodOfComplete
import Definitions.hex_ce.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltWittEqZeroOfPrimeMulEqZero
import Definitions.hex_37.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegersCompleteDVR
import Definitions.hex_d7.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CocycleTwistCoboundaryOnBall
import Definitions.hex_d2.hex_52.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NearPiSepComplete
import Definitions.hex_ff.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachInclusionInjectiveSaturatedInter
import Definitions.hex_d6.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisFixedSubringTensorWittSaturatedComplete
import Definitions.hex_7a.hex_04.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisFixedTensorWittCompletePiAdicModEll
import Definitions.hex_84.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusConstantsPiAdicFiltrationModEll
import Definitions.hex_47.hex_82.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltInvariantApproxByEpsilonRootsClosure
import Definitions.hex_74.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FixedByCyclotomicKernelEtalePhiSolutionMemWach
import Theorems.hex_76.hex_31.Thm_GlobalTheory_HWL_Rational_const_dvd
import Theorems.hex_54.hex_44.Thm_GlobalTheory_HWL_Rational_isUnit_pi
import Theorems.hex_b5.hex_42.Thm_GlobalTheory_HWL_Rational_dense
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f8.hex_08.Thm_GlobalTheory_DecomplFrob_const_dvd
import Theorems.hex_5a.hex_f3.Thm_GlobalTheory_HWL_Rational_near_closed
import Theorems.hex_d4.hex_df.Thm_GlobalTheory_PrincipalCompletion_dense


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL GlobalTheory.Decompl GlobalTheory.Cyc
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.Rational
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n s : ℕ}
    {Γ : WGam PD LL O v n s} {R : WSer Γ} {RA RW : Type} [CommRing RA] [CommRing RW] [Algebra O RA]
    [Algebra O RW] {inclR : RA →ₐ[O] RW} {φR : RW →ₐ[O] RW} {gR : G → (RW →ₐ[O] RW)} {πA : RA}
    (I : WIo R RA RW inclR φR gR πA)
namespace GlobalTheory.HWL.Rational
theorem _root_.solution [IsDomain O] [IsDiscreteValuationRing O] {p : ℕ} (hp : PD.p = p) (hp0 : (p : O) ≠ 0)
    (hinj : Function.Injective inclR) (hE : Function.Injective I.ioE)
    (htf : ∀ x : RW, (p : RW) * x = 0 → x = 0)
    (hsep : ∀ x : RW, (∀ k : ℕ, ∃ r, x = (p : RW) ^ k * r) → x = 0)
    (hsat : ∀ (y : RA) (x : RW), inclR y = (p : RW) * x → ∃ y', inclR y' = x)
    (hnear : ∀ x : RW, (∀ m, Near (inclR : RA →+* RW) p (inclR πA) m x) → ∃ r, x = (p : RW) * r)
    (x : RW) (hx : ∀ m, ∃ e, Near (inclR : RA →+* RW) p (inclR πA) m (x - I.ioE e)) :
    ∃ e r, x - I.ioE e = (p : RW) * r := by
  have hio : Function.Injective I.io := fun a b h =>
    R.EE_inj (hE (by rw [I.ioE_ext, I.ioE_ext, h]))
  have hu := isUnit_pi I
  have hπ : inclR πA = inclR (I.io letπ) := congrArg inclR I.io_π.symm
  rw [hπ] at hu hnear hx
  exact near_closed (p := p) (inclR : RA →+* RW) (I.io : LetA O n →+* RA)
    (algebraMap _ R.EE) (I.ioE : R.EE →+* RW) I.ioE_ext hu (dense R hp) hnear
    (const_dvd (inclR : RA →+* RW) I.io _ hp0 hu hinj hio htf hsep hsat hnear) x hx
end GlobalTheory.HWL.Rational
