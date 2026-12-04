-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln03.Pf.kap_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T01:09:36.84517+00:00
-- url     : https://prove2.me/submissions/74e2e34e-ae0f-4a8e-b6f2-c9c54d835d4c

import Definitions.hex_76.hex_a4.Def_Formalism_SharpRestriction_LevelLetterCocycles_MapEvalPsPi
import Definitions.hex_51.hex_6e.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfLvLoc
import Theorems.hex_40.hex_eb.Thm_Formalism_MainNotions_N_Ln03_Pf_LvLoc_phiIt_mem
import Theorems.hex_ad.hex_25.Thm_Formalism_MainNotions_N_Ln03_Pf_LvLoc_latOf_P5M_of_p5_of_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln03 Formalism.MainNotions.N.Ln03.Pf
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br Formalism.ExponentWindows Formalism.ExponentWindows.G Formalism.MainNotions.N.Ln03 TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL : Type} [Field LL] [Algebra Qp LL]
    {O : Type} [CommRing O] [Algebra O LL] [TopologicalSpace LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n] {W : LocWach PD LL O v n}
open LvLoc
variable {hR : Ring9 W} {uZ : ℤ_[PD.p]ˣ} {ιZ : ℤ_[PD.p] →+* O} {T : LocLat G Qp LL O} {c : ZMod n}
namespace Formalism.MainNotions.N.Ln03.Pf
theorem _root_.solution (C : Coord W (baseIdOf hR) T) (ell : ℕ) (Λ κ : PowerSeries O) {M h : ZMod n → ℕ}
    (hP5 : Formalism.MainNotions.DeltaInvariantLattices.P5W W) (hT : IsCrys PD T.ρ) (hJ : Formalism.MainNotions.DeltaInvariantLattices.JumpsLet W T M h)
    (hs : W.s = 1) (hRA : RingA W) (m : ℕ) (hm : ∀ i, M i ≤ m)
    (hκ : κ = Λ * ∏ s ∈ Finset.range ell, (baseIdOf hR).Bs.p s ^ m) :
    ∀ w ∈ (latOf C).W c ell Λ, κ • w ∈ (latOf C).N c := by
  intro w hw
  have hL : ∀ i, (latOf C).P5M i m := latOf_P5M_of_p5_of_le C (hP5 T M h hT hJ) hs hRA m hm
  rw [hκ, mul_comm, mul_smul]
  have hw' : Λ • w ∈ (latOf C).pull (c - (ell : ZMod n)) ell := hw
  have hc : c - (ell : ZMod n) + (ell : ZMod n) = c := sub_add_cancel _ _
  refine Submodule.span_induction (p := fun y _ =>
    (∏ s ∈ Finset.range ell, (baseIdOf hR).Bs.p s ^ m) • y ∈ (latOf C).N c) ?_ ?_ ?_ ?_ hw'
  · rintro _ ⟨u, hu, rfl⟩
    have := phiIt_mem (latOf C) m hL (c - (ell : ZMod n)) ell u hu
    rwa [hc] at this
  · rw [smul_zero]
    exact Submodule.zero_mem _
  · intro y z _ _ hy hz
    rw [smul_add]
    exact Submodule.add_mem _ hy hz
  · intro a y _ hy
    rw [smul_smul, mul_comm, ← smul_smul]
    exact Submodule.smul_mem _ a hy
end Formalism.MainNotions.N.Ln03.Pf
