-- Prove2me | solution 1 for PositivityTheory.LocalTateOrthogonality.Orth.orthL_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:41:23.043563+00:00
-- url     : https://prove2.me/submissions/05ea6e03-d3c7-46c5-8520-ee8a509db2a1

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d3.hex_f9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ChainRows
import Definitions.hex_f9.hex_33.Def_Development_AutomorphicSpectrum_Definitions_NonGaloisLines_TopLine
import Definitions.hex_e3.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBlochKatoCocycleOfCrysDeRhamPair
import Definitions.hex_c1.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineCoboundaryLift
import Definitions.hex_d9.hex_01.Def_Development_WeilBound_CoreStatements_EulerCharacteristicCounts_ExistsCochain
import Theorems.hex_0a.hex_7b.Thm_PositivityTheory_LocalTateOrthogonality_Orth_pr_smul_right
import Theorems.hex_b6.hex_26.Thm_PositivityTheory_LocalTateOrthogonality_Orth_exists_cochain
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_81.hex_4a.Thm_GlobalTheory_ExpImage_Lifts_mul
import Theorems.hex_b6.hex_88.Thm_GlobalTheory_ExpImage_Solv_mul
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations TensorProduct Module
open PositivityTheory PositivityTheory.LocalTateOrthogonality PositivityTheory.LocalTateOrthogonality.Orth
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR] [TopologicalSpace Qp]
    (PD : PeriodData G Qp K₀ K B BdR)
namespace PositivityTheory.LocalTateOrthogonality.Orth
theorem _root_.solution
    (hfund : ∀ (LL : Type) [Field LL] [Algebra Qp LL],
      (∀ (u : LL ⊗[Qp] B) (w : LL ⊗[Qp] BdR), ∃ (x : LL ⊗[Qp] B) (y : LL ⊗[Qp] BdR),
      y ∈ FilV PD (LL := LL) (V := LL) 0 ∧ x - φVB PD (LL := LL) (V := LL) x = u ∧
        ιV PD (LL := LL) (V := LL) x - y = w) ∧
      ∀ x : LL ⊗[Qp] B, φVB PD (LL := LL) (V := LL) x = x →
      ιV PD (LL := LL) (V := LL) x ∈ FilV PD (LL := LL) (V := LL) 0 → ∃ v : LL, x = v ⊗ₜ[Qp] (1 : B))
    (hlift : ∀ (LL : Type) [Field LL] [Algebra Qp LL] [TopologicalSpace LL] (O : Type) [CommRing O]
      [Algebra O LL], GoodO (Qp := Qp) LL O → ∀ A : GRep G Qp LL O, IsDR PD A.ρ →
      ∀ (c : G → A.V) (x : A.V ⊗[Qp] B), (∀ g, c g ⊗ₜ[Qp] (1 : B) = actVB PD A.ρ g x - x) →
      x - φVB PD (LL := LL) (V := A.V) x ∈ Dcris PD A.ρ ∧ ∃ d ∈ DdR PD A.ρ,
        ιV PD (LL := LL) (V := A.V) x - d ∈ FilV PD (LL := LL) (V := A.V) 0)
    (hcont : LocalSituation.contCore PD) : GlobalTheory.CompanionTheory.LocDual.OrthL PD := by
  intro LL _ _ _ O _ _ hO A A' P hP hdR a ha b hb
  obtain ⟨-, x, hx⟩ := ha
  obtain ⟨⟨hbc, hb⟩, β, hβ⟩ := hb
  by_cases h0 : ∀ v v', P v v' = 0
  · refine ⟨0, continuous_const, ?_⟩
    rw [map_zero]
    funext z
    exact (h0 _ _).symm
  push Not at h0
  obtain ⟨v₀, v₀', hv⟩ := h0
  have : IsTopologicalRing LL := hO.2.2.2.1
  have hPc : Continuous fun z : A.V × A'.V => P z.1 z.2 :=
    IsModuleTopology.continuous_bilinear_of_finite_left P
  have hχ : Continuous fun g => ((cycLL PD LL g : LLˣ) : LL) := by
    have : (fun g => ((cycLL PD LL g : LLˣ) : LL)) =
        fun g => P (A.ρ g v₀) (A'.ρ g v₀') * (P v₀ v₀')⁻¹ := by
      funext g
      rw [hP.1, mul_inv_cancel_right₀ hv]
    rw [this]
    exact (hPc.comp ((A.cont v₀).prodMk (A'.cont v₀'))).mul continuous_const
  let A1 : GRep G Qp LL O :=
    { V := LL
      ρ := charRep (cycLL PD LL)
      cont := fun y => hχ.mul continuous_const }
  obtain ⟨h₁, d, h₂, hd⟩ := hlift LL O hO A hdR a x hx
  obtain ⟨f, w, hf, hdf⟩ := exists_cochain PD hP.1 (hfund LL).1 (hfund LL).2 a x hx h₁ d h₂ hd b hb β hβ
  refine ⟨f, ?_, hdf⟩
  let e := Module.finBasis LL A'.V
  refine hcont LL O hO A1 _ (fun i => pr P B x (e i ⊗ₜ[Qp] 1)) (fun i g => e.coord i (b g))
    (fun i => (IsModuleTopology.continuous_of_linearMap (e.coord i)).comp hbc) w f (fun g => ?_)
  refine (hf g).trans ?_
  congr 1
  conv_lhs => rw [← e.sum_repr (b g), TensorProduct.sum_tmul, map_sum]
  exact Finset.sum_congr rfl fun i _ => pr_smul_right P x _ _ _
end PositivityTheory.LocalTateOrthogonality.Orth
