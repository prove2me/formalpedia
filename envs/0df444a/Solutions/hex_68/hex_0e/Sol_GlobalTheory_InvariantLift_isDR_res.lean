-- Prove2me | solution 1 for GlobalTheory.InvariantLift.isDR_res
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:18:42.902332+00:00
-- url     : https://prove2.me/submissions/40074597-a939-426b-834c-1fa402f08cf8

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_fb.hex_08.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamFilQuotientXiPowerAinf
import Definitions.hex_0a.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyThetaOnBdRPlusPeriodData
import Definitions.hex_cb.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankCyclotomicExtAndCyclotomicCharSurjective
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_aa.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_XiQuotientInvariantsLiftRationally
import Theorems.hex_c7.hex_23.Thm_GlobalTheory_InvariantLift_mem_Dcris
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.InvariantLift
open TensorProduct Module
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.MainNotions.N Formalism.MainNotions.LocalSituation
variable {R F LL O G H : Type} [CommRing R] [Field F] [Field LL] [CommRing O] [Algebra R F]
  [Algebra F LL] [Algebra O LL] [TopologicalSpace LL] [Group G] [TopologicalSpace G]
  [Group H] [TopologicalSpace H] [TopologicalSpace F] [IsTopologicalRing LL]
  [IsModuleTopology F LL] [FiniteDimensional F LL]
  {K₀ K K₀' K' : Type} [Field K₀] [Field K] [Field K₀'] [Field K']
  [Algebra F K₀] [Algebra F K] [Algebra K₀ K] [IsScalarTower F K₀ K]
  [Algebra F K₀'] [Algebra F K'] [Algebra K₀' K'] [IsScalarTower F K₀' K']
  {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra F B] [Algebra F BdR]
  [Algebra K₀ B] [IsScalarTower F K₀ B] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower F K BdR]
  [IsScalarTower K₀ K BdR] [IsScalarTower F K₀ BdR]
  [Algebra K₀' B] [IsScalarTower F K₀' B] [Algebra K₀' BdR] [Algebra K' BdR] [IsScalarTower F K' BdR]
  [IsScalarTower K₀' K' BdR] [IsScalarTower F K₀' BdR]
namespace GlobalTheory.InvariantLift
theorem _root_.solution (PD : PeriodData G F K₀ K B BdR) (PD' : PeriodData H F K₀' K' B BdR)
    (f : H →* G) (hf : Continuous f) (T : LocLat G F LL O) (S : Subgroup G) (hS : ∀ h, f h ∈ S)
    (hact : ∀ h b, PD'.actB h b = PD.actB (f h) b)
    (hcr : finrank LL ↥(⨅ g : S, LinearMap.ker (actVB PD T.ρ (g : G) - LinearMap.id)) =
      finrank F K₀ * finrank LL T.V)
    (hK : finrank F K₀' = finrank F K₀) (hO : GoodO (Qp := F) F R) (hF : fontCore PD') :
    IsDR PD' (resRep R f hf T).ρ := by
  obtain ⟨⟨hfin, hle⟩, -, h3⟩ := hF F R hO (resRep R f hf T)
  apply h3
  apply le_antisymm hle
  set W := ⨅ g : S, LinearMap.ker (actVB PD T.ρ (g : G) - LinearMap.id) with hW
  have hmem : ∀ x : W, (x : T.V ⊗[F] B) ∈ Dcris PD' (resRep R f hf T).ρ := by
    rintro ⟨x, hx⟩
    rw [hW, Submodule.mem_iInf] at hx
    refine (mem_Dcris PD' (resRep R f hf T).ρ x).mpr fun h => ?_
    have h1 := hx ⟨f h, hS h⟩
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at h1
    have h2 : ∀ y : T.V ⊗[F] B, actVB PD' (resRep R f hf T).ρ h y = actVB PD T.ρ (f h) y := by
      intro y
      induction y using TensorProduct.induction_on with
      | zero => exact (map_zero _).trans (map_zero _).symm
      | tmul v b =>
        change T.ρ (f h) v ⊗ₜ[F] PD'.actB h b = T.ρ (f h) v ⊗ₜ[F] PD.actB (f h) b
        rw [hact]
      | add x y hx hy => exact (map_add _ x y).trans ((congrArg₂ (· + ·) hx hy).trans (map_add _ x y).symm)
    exact (h2 x).trans h1
  let j : W →ₗ[F] ↥(Dcris PD' (resRep R f hf T).ρ) :=
    LinearMap.codRestrict _ (W.subtype.restrictScalars F) hmem
  have hj : Function.Injective j := fun x y h => Subtype.ext (congrArg Subtype.val h :)
  have h4 := LinearMap.finrank_le_finrank_of_injective hj
  rw [← Module.finrank_mul_finrank F LL W, hcr, mul_left_comm, Module.finrank_mul_finrank, ← hK] at h4
  exact h4
end GlobalTheory.InvariantLift
