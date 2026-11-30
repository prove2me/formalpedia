-- Prove2me | solution 1 for GlobalTheory.NL.WDiv.Q_test
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T03:57:22.920505+00:00
-- url     : https://prove2.me/submissions/97333429-5ba4-4a9f-99dc-8f843cc6fc0f

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_44.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ProdPrimePowDvd
import Definitions.hex_37.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegersCompleteDVR
import Definitions.hex_e4.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachWeierstrassTestAndDensity
import Theorems.hex_7d.hex_1d.Thm_GlobalTheory_NL_WDiv_not_isUnit_sub_one
import Theorems.hex_a3.hex_33.Thm_GlobalTheory_NL_WDiv_test
import Theorems.hex_ca.hex_07.Thm_GlobalTheory_NL_WDiv_prod_prim
import Theorems.hex_22.hex_d3.Thm_GlobalTheory_NL_WDiv_Q_eq
import Theorems.hex_00.hex_2e.Thm_GlobalTheory_NL_WDiv_lev_eq
import Theorems.hex_42.hex_f9.Thm_GlobalTheory_NL_WDiv_ev_X
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.WDiv
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n)
variable [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
  [IsFractionRing O LL]
namespace GlobalTheory.NL.WDiv
theorem _root_.solution (hl : ¬ IsUnit (PD.p : O)) {μ₀ : O} (h₀ : IsPrimitiveRoot μ₀ (PD.p ^ W.s)) (k : ℕ)
    (a : LetA O n) (ha : ∀ i ζ, IsPrimitiveRoot ζ (PD.p ^ W.s) → a ∈ van W i ζ k) : W.Q ^ k ∣ a := by
  have hs : W.s = W.s - 1 + 1 := by have := W.s_pos; omega
  have hpos : 0 < PD.p ^ W.s := pow_pos PD.hp.pos _
  have hi := IsFractionRing.injective O LL
  have key : ∀ i, (W.Q ^ k) i ∣ a i := fun i => by
    rw [Pi.pow_apply, Q_eq, prod_prim PD.hp (hs ▸ h₀), ← hs]
    refine test (L := LL) _ (fun μ hμ => not_isUnit_sub_one PD.hp hl
      ((mem_primitiveRoots hpos).1 hμ).pow_eq_one) (fun μ => ev W i (algebraMap O LL μ))
      (fun μ hμ => ev_X W i μ hpos (((mem_primitiveRoots hpos).1 hμ).map_of_injective hi)) k _
      (fun μ hμ => ?_)
    rw [← lev_eq]
    exact Ideal.mem_span_singleton.1 (ha i _ (((mem_primitiveRoots hpos).1 hμ).map_of_injective hi))
  choose b hb using key
  exact ⟨b, funext hb⟩
end GlobalTheory.NL.WDiv
