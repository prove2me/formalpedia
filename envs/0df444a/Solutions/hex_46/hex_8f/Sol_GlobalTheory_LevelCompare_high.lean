-- Prove2me | solution 1 for GlobalTheory.LevelCompare.high
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:22:03.237543+00:00
-- url     : https://prove2.me/submissions/8e6a3618-babe-4cb7-8f86-0a67746b007c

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
import Theorems.hex_91.hex_10.Thm_GlobalTheory_LevelCompare_Nlev_eq_map
import Theorems.hex_69.hex_0c.Thm_GlobalTheory_LevelCompare_crisLev_iter
import Theorems.hex_e2.hex_92.Thm_GlobalTheory_LevelCompare_map_gradedSer
import Theorems.hex_d5.hex_32.Thm_GlobalTheory_LevelCompare_map_serSpan
import Theorems.hex_d7.hex_25.Thm_GlobalTheory_LevelCompare_serSpan_closed
import Theorems.hex_19.hex_e9.Thm_GlobalTheory_LevelCompare_serSpan_serSpan
import Theorems.hex_8c.hex_3c.Thm_GlobalTheory_LevelCompare_twist_comp
import Theorems.hex_05.hex_81.Thm_GlobalTheory_LevelCompare_twist_one_injective
import Theorems.hex_56.hex_4e.Thm_P2M_GlobalTheory_LevelCompare__V_inj_af240dc087d9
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
theorem solution [CharZero LL] (hT : IsCrys PD T.ρ) (j : ℕ) (hζ : IsPrimitiveRoot ζ (PD.p ^ (W.s + j))) :
    Nlev W T i ζ = serSpan LL (phiSer PD T j ''
      (serSpan LL (Set.range (tie.levB T (i - (j : ZMod n)) (ζ ^ (PD.p ^ j)))) : Set (ℤ → T.V ⊗[Qp] B))) ∧
    ∀ τ : K →ₐ[Qp] LL, (Nlev W T (i - (j : ZMod n)) (ζ ^ (PD.p ^ j)) =
        gradedSer fun a => toDR (PD := PD) T (FilLet W T (i - (j : ZMod n)) τ a)) →
      Nlev W T i ζ = gradedSer fun a => toDR (PD := PD) T
        ((FilLet W T (i - (j : ZMod n)) τ a).map (φVB PD (LL := LL) (V := T.V) ^ j)) := by
  have hp : (PD.p : LL) ^ j ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 PD.hp.ne_zero)
  have h1 := Nlev_eq_map T i ζ tie
  rw [crisLev_iter T tie hT j i ζ hζ, ← Submodule.map_comp, twist_comp, one_mul] at h1
  constructor
  · have e : phiSer PD T j = twist ((PD.p : LL) ^ j)
        ((ιV PD (LL := LL) (V := T.V)).comp (φVB PD (LL := LL) (V := T.V) ^ j)) :=
      funext fun u => funext fun k => map_smul _ _ _
    rw [e, ← map_serSpan hp _ _ (fun y hy => (serSpan_closed hy).1), serSpan_serSpan]
    exact h1
  · intro τ h
    have h2 : crisLev T (i - (j : ZMod n)) (ζ ^ PD.p ^ j) tie = gradedSer (FilLet W T (i - (j : ZMod n)) τ) := by
      apply Submodule.map_injective_of_injective (twist_one_injective (ιV_inj (PD := PD) (LL := LL) (V := T.V)))
      rw [← Nlev_eq_map, h, map_gradedSer one_ne_zero]
      rfl
    rw [h1, h2, map_gradedSer hp]
    simp only [Submodule.map_comp]
    rfl
