-- Prove2me | solution 1 for GlobalTheory.LevelCompare.crisLev_iter
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:22:01.081297+00:00
-- url     : https://prove2.me/submissions/754fcec9-1cc2-4840-9a1c-71abe3d99f83

import Mathlib
import Definitions.hex_4b.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantLattices
import Definitions.hex_79.hex_be.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_GradedSeries
import Definitions.hex_d8.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfSumSmul
import Definitions.hex_b4.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanIsLinesOfGraded
import Definitions.hex_a0.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffEqOfApply
import Definitions.hex_79.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AntitoneFiltrationExistsAdaptedLinearIndepSet
import Definitions.hex_00.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamComponentWachLetterBasisFiltration
import Definitions.hex_e4.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachWeierstrassTestAndDensity
import Definitions.hex_05.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLevelExpansionAtRootOfUnity
import Definitions.hex_d3.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ISupIndepDdRE
import Definitions.hex_3e.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEqOfExhaustive
import Definitions.hex_0a.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EventuallyClosedOfDictClosed
import Definitions.hex_da.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeAtLevelsIffUpToLevel
import Theorems.hex_b4.hex_ca.Thm_GlobalTheory_LevelCompare_crisLev_step
import Theorems.hex_e6.hex_ad.Thm_GlobalTheory_LevelCompare_twist_apply
import Theorems.hex_8c.hex_3c.Thm_GlobalTheory_LevelCompare_twist_comp
import Theorems.hex_c7.hex_4a.Thm_GlobalTheory_NL_LevPt_lev_values

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LevelCompare
open PowerSeries Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.DeltaInvariantLattices TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.GradedSeries GlobalTheory.WachTie GlobalTheory.SenLines
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n) (T : LocLat G Qp LL O) (i : ZMod n) (ζ : LL)
variable {W} {Zl Ai : Type} [CommRing Zl] [CommRing Ai] [Algebra Zl O] [Algebra Zl Ai]
    {RW : Type} [CommRing RW] [Algebra O RW]
    {inclR : (O ⊗[Zl] Ai) →ₐ[O] RW} {φR : RW →ₐ[O] RW} {gR : G → (RW →ₐ[O] RW)} {πA : O ⊗[Zl] Ai}
    {E : EtTie W (O ⊗[Zl] Ai) RW inclR φR gR πA} {ιdR : Ai →+* BdR} {p1 : Ai} {tS zS : BdR}
    (tie : CmpTie W E ιdR p1 tS zS)
theorem solution [CharZero LL] (hT : IsCrys PD T.ρ) (j : ℕ) : ∀ (i : ZMod n) (ζ : LL),
    IsPrimitiveRoot ζ (PD.p ^ (W.s + j)) → crisLev T i ζ tie =
      (crisLev T (i - (j : ZMod n)) (ζ ^ PD.p ^ j) tie).map
        (twist ((PD.p : LL) ^ j) (φVB PD (LL := LL) (V := T.V) ^ j)) := by
  induction j with
  | zero =>
    intro i ζ _
    rw [show twist ((PD.p : LL) ^ 0) (φVB PD (LL := LL) (V := T.V) ^ 0) = LinearMap.id from
      LinearMap.ext fun u => funext fun k => by simp [twist_apply]]
    simp
  | succ j ih =>
    intro i ζ hζ
    have hQ : IsUnit (W.lev i ζ W.Q) := by
      rw [isUnit_iff_constantCoeff, isUnit_iff_ne_zero, Ne,
        (GlobalTheory.NL.LevPt.lev_values W i ζ ⟨_, hζ⟩).2.2.2.2.1]
      intro h
      have := Nat.pow_right_injective PD.hp.two_le (h.unique hζ)
      omega
    rw [crisLev_step T i ζ tie hT ⟨_, hζ⟩ hQ, ih (i - 1) (ζ ^ PD.p)
      (hζ.pow (pow_pos PD.hp.pos _) (by rw [← add_assoc, pow_succ'])), ← Submodule.map_comp, twist_comp,
      ← pow_mul, ← pow_succ', ← pow_succ', sub_sub, add_comm 1, Nat.cast_succ, pow_succ' (φVB PD)]
    rfl
