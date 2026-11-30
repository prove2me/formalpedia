-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln03.Pf.LvLoc.latOf_P5M_of_p5_of_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:26:55.758972+00:00
-- url     : https://prove2.me/submissions/5504a4cc-fb25-4154-bd6b-576c2b0da62e

import Definitions.hex_76.hex_a4.Def_Formalism_SharpRestriction_LevelLetterCocycles_MapEvalPsPi
import Definitions.hex_51.hex_6e.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfLvLoc
import Theorems.hex_7f.hex_91.Thm_Formalism_MainNotions_WachCoordinates_Br_BaseId_d_q
import Theorems.hex_33.hex_32.Thm_Formalism_MainNotions_WachCoordinates_Br_Coord_t_letter
import Theorems.hex_52.hex_b9.Thm_Formalism_MainNotions_WachCoordinates_Br_qP_pow_mem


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
open Formalism.MainNotions.N.Ln03.Pf.LvLoc
namespace Formalism.MainNotions.N.Ln03.Pf.LvLoc
theorem _root_.solution (C : Coord W (baseIdOf hR) T) {M h : ZMod n → ℕ} (hp5 : Formalism.MainNotions.DeltaInvariantLattices.p5 W T M h)
    (hs : W.s = 1) (hRA : RingA W) (m : ℕ) (hm : ∀ i, M i ≤ m) (i : ZMod n) : (latOf C).P5M i m := by
  intro x hx
  show C.t i ((baseIdOf hR).Bs.q ^ m • (latOf C).φ i x) ∈ W.N T
  rw [C.t_smul, map_pow, BaseId.d_q]
  have h1 : C.t i ((latOf C).φ i x) = W.φD T (C.t (i - 1) x) := by
    show (((C.θ i) ((C.θ i).symm (φl W T i (C.θ (i - 1) x))) : ↥(DDl W T i)) : W.DD T) = _
    rw [AddEquiv.apply_symm_apply]
    rfl
  rw [h1]
  have h2 : C.t (i - 1) x ∈ W.Nl T (i - 1) := Submodule.mem_map.2 ⟨_, hx, C.t_letter (i - 1) x⟩
  have h4 := qP_pow_mem hs hRA (W.N T) (hp5.1 i _ h2)
  have e : qP W ^ m = qP W ^ (m - M i) * qP W ^ M i := by rw [← pow_add, Nat.sub_add_cancel (hm i)]
  rw [e, mul_smul]
  exact (W.N T).smul_mem _ h4
end Formalism.MainNotions.N.Ln03.Pf.LvLoc
