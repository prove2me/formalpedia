-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln03.K8.classAtRoot_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:31:44.671121+00:00
-- url     : https://prove2.me/submissions/b3d8d6fa-f66d-4418-9dfb-0a1af77b84d5

import Definitions.hex_2b.hex_84.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_LevBMemFil
import Definitions.hex_aa.hex_cc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_KerEqOfSpan
import Definitions.hex_a3.hex_28.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_GradedClassDecomposition
import Theorems.hex_e4.hex_3f.Thm_Formalism_MainNotions_N_Ln03_K8_levB_mem_fil


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln03 Formalism.MainNotions.N.Ln03.K8
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br Formalism.ExponentWindows Formalism.ExponentWindows.G TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL : Type} [Field LL] [Algebra Qp LL]
    {O : Type} [CommRing O] [Algebra O LL] [TopologicalSpace LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n] {W : LocWach PD LL O v n}
    {Lb : LevB W} {hR : Ring9 W} {uZ : ℤ_[PD.p]ˣ} {ιZ : ℤ_[PD.p] →+* O}
    {T : LocLat G Qp LL O} {C : Coord W (baseIdOf hR) T} {c : ZMod n}
namespace Formalism.MainNotions.N.Ln03.K8
theorem _root_.solution (hP4 : LevelMapHodgeFiltration W) (hcrys : IsCrys PD T.ρ)
    (hLb : ∀ (i : ZMod n) (ζ : LL) (x : ↥(W.N T)) (k : ℤ),
      W.levN T i ζ x k = ιV PD (LL := LL) (V := T.V) (Lb.levB T i ζ x k))
    (s : ℕ) (hfilt : IsFilt (FilD W T c s)) (ζ : Rs LL PD.p s) (a : LetA O n) (x : ↥(W.N T)) :
    classAtRoot c hP4 hcrys hLb s ζ (a • x) =
      PowerSeries.constantCoeff (W.lev c ζ a) • classAtRoot c hP4 hcrys hLb s ζ x := by
  show Submodule.Quotient.mk _ = _ • Submodule.Quotient.mk _
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, Submodule.mem_comap, Submodule.mem_pi]
  intro k _
  show ιV PD (LL := LL) (V := T.V) (Lb.levB T c ζ (a • x) k -
      PowerSeries.constantCoeff (W.lev c ζ a) • Lb.levB T c ζ x k) ∈ FilLev W T c s (1 - k)
  rw [map_sub, LinearMap.map_smul (ιV PD (LL := LL) (V := T.V)), ← hLb, ← hLb, W.levN_smul]
  obtain ⟨m, hm⟩ := W.levN_supp T c ζ x
  have hsupp : Function.support (fun j : ℕ => PowerSeries.coeff j (W.lev c ζ a) • W.levN T c ζ x (k - j)) ⊆
      ↑(Finset.range ((k - m).toNat + 1)) := by
    intro j hj
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra hlt
    apply hj
    show PowerSeries.coeff j (W.lev c ζ a) • W.levN T c ζ x (k - j) = 0
    rw [hm (k - j) (by omega), smul_zero]
  rw [finsum_eq_sum_of_support_subset _ hsupp, Finset.sum_range_succ',
    PowerSeries.coeff_zero_eq_constantCoeff_apply, Nat.cast_zero, sub_zero, add_sub_cancel_right]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [hLb]
  refine Submodule.smul_mem _ _ ?_
  have h1 := levB_mem_fil (c := c) hP4 hcrys hLb s ζ x (k - ((j + 1 : ℕ) : ℤ))
  exact hfilt.1 (show 1 - k ≤ -(k - ((j + 1 : ℕ) : ℤ)) by push_cast; omega) h1
end Formalism.MainNotions.N.Ln03.K8
