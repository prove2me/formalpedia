-- Prove2me | solution 1 for GlobalTheory.SenMult.senLat_of_tie
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T01:38:45.684724+00:00
-- url     : https://prove2.me/submissions/977fef67-a08c-4bb0-88fa-54c397c81ad4

import Mathlib
import Definitions.hex_14.hex_27.Def_Formalism_SharpRestriction_LevelLetterCocycles_InvariantsGenerators
import Definitions.hex_2c.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_JSmul
import Definitions.hex_f5.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharpolyOfDiagWith
import Definitions.hex_3e.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEqOfExhaustive
import Definitions.hex_0a.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EventuallyClosedOfDictClosed
import Definitions.hex_c7.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MapDcrisEqDdRCrystallineUnramified
import Definitions.hex_f0.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankSpanImageEqCard
import Definitions.hex_b4.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanIsLinesOfGraded
import Definitions.hex_3f.hex_23.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsPtPrimitiveRoot
import Definitions.hex_d3.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ISupIndepDdRE
import Definitions.hex_2f.hex_03.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachExpansionLatticeGradedOfLevelLe
import Definitions.hex_f6.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AevalEqZeroOfDiag
import Theorems.hex_70.hex_54.Thm_GlobalTheory_Cmp_JumpDict_filV_sep
import Theorems.hex_8c.hex_0e.Thm_GlobalTheory_NL_GradedLat_zpow_ne_one
import Theorems.hex_15.hex_c6.Thm_GlobalTheory_Per_FilCount_filV_antitone
import Theorems.hex_0d.hex_a9.Thm_GlobalTheory_Per_FilCount_filV_exhaustive
import Theorems.hex_fe.hex_25.Thm_GlobalTheory_SenMult_adapted_basis
import Theorems.hex_3f.hex_ee.Thm_GlobalTheory_SenMult_clauses_of_lines
import Theorems.hex_48.hex_38.Thm_GlobalTheory_SenMult_lines_of_coeff
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SenMult
open PowerSeries Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.AdmLoc GlobalTheory.IndefiniteRowSideFullHecke.DiagonalQuotientEigen GlobalTheory.SenLines TensorProduct
open GlobalTheory.WachTie.MatF
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n) (T : LocLat G Qp LL O) (J : O⟦X⟧ →ₐ[O] O⟦X⟧) (i : ZMod n)
open Formalism.MainNotions
theorem solution [CharZero LL] [IsDomain O] [IsPrincipalIdealRing O] [IsFractionRing O LL]
    {Zl Ai : Type} [CommRing Zl] [CommRing Ai] [Algebra Zl O] [Algebra Zl Ai]
    {RW : Type} [CommRing RW] [Algebra O RW]
    {inclR : (O ⊗[Zl] Ai) →ₐ[O] RW} {φR : RW →ₐ[O] RW} {gR : G → (RW →ₐ[O] RW)} {πA : O ⊗[Zl] Ai}
    {E : EtTie W (O ⊗[Zl] Ai) RW inclR φR gR πA} {ιdR : Ai →+* BdR} {p1 : Ai} {tS zS : BdR}
    (tie : CmpTie W E ιdR p1 tS zS) (hs : W.s = 1) (hK : Function.Surjective (algebraMap K₀ K))
    (hJ : QFrame W W.gam J) (Pt : ZMod n → LL → (K →ₐ[Qp] LL) → Prop) (h4 : DeltaInvariantLattices.P4W W Pt)
    (hPt : ∀ i τ, tableLineDegreeTwo.Over W.emb i τ → ∃ ζ, IsPrimitiveRoot ζ PD.p ∧ Pt i ζ τ)
    (hb : ∀ T : LocLat G Qp LL O, IsCrys PD T.ρ →
      ∃ b : Module.Basis (Fin (Module.finrank LL T.V)) (LetA O n) ↥(W.N T), ∀ k, (b k : W.DD T) ∈ W.NΔ T)
    (hd : ∀ T : LocLat G Qp LL O, IsCrys PD T.ρ → ∀ τ : K →ₐ[Qp] LL, FiniteDimensional LL ↥(DdRE PD T.ρ τ) ∧
      Module.finrank LL ↥(DdRE PD T.ρ τ) = Module.finrank LL T.V) : tableLineDegreeTwo.SenLat W := by
  intro T hcr i τ hτ y k
  obtain ⟨ζ, hζ, hP⟩ := hPt i τ hτ
  obtain ⟨b, hb⟩ := hb T hcr
  obtain ⟨hfd, hr⟩ := hd T hcr τ
  obtain ⟨u, d, hd, hsp, hu⟩ := adapted_basis (DdRE PD T.ρ τ) (FildR PD T.ρ τ) _ hr
    (fun a b hab => inf_le_inf_left _ (GlobalTheory.Per.FilCount.filV_antitone PD hab)) (fun a => inf_le_left)
    (fun x hx => (GlobalTheory.Per.FilCount.filV_exhaustive PD (LL := LL) x).imp fun a ha => ⟨hx, ha⟩)
    (fun x hx => GlobalTheory.Cmp.JumpDict.filV_sep PD (LL := LL) x fun a => (hx a).2)
  obtain ⟨-, h41, h42⟩ := (h4 T hcr).2 i ζ τ hP
  have hL := lines_of_coeff W T i hK τ hτ ζ
    (fun x k => ⟨_, tie.levB_mem T i ζ x k, (tie.levN_eq T i ζ x k).symm⟩) h41 h42 u d hd hsp
  have hg := W.gam_gen
  have hζ' : IsPrimitiveRoot ζ (PD.p ^ 1) := by rwa [pow_one]
  have hv : ((1 : ℕ) : WithTop ℚ) ≤ v (algebraMap O LL (W.χΓ W.gam : O) - ((1 : ℕ) : LL)) := by
    rw [Nat.cast_one (R := LL), hg, hs]
  have := clauses_of_lines W T J i hJ b hb ζ hζ
    (GlobalTheory.NL.GradedLat.zpow_ne_one _ PD.hp W.v_l W.s_pos W.s_two hg)
    (tie.lev_Γ _ i ζ ζ 1 1 hζ' hv (pow_one ζ).symm)
    (fun x hx k => by
      rw [tie.levN_eq, tie.levN_eq, tie.levB_Γ T hcr _ i ζ ζ 1 1 hζ' hv (pow_one ζ).symm x hx k, map_smul])
    u d hd hL y k
  simp only [multV, hu]
  exact this
