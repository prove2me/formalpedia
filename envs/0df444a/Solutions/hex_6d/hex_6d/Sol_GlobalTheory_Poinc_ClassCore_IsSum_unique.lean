-- Prove2me | solution 1 for GlobalTheory.Poinc.ClassCore.IsSum.unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T03:53:18.618775+00:00
-- url     : https://prove2.me/submissions/243b8d18-47ab-49c4-921a-e815bcc16bc7

import Mathlib
import Definitions.hex_b6.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LabRange
import Definitions.hex_02.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSetupStalkNoetherianNormalFractionRing
import Definitions.hex_62.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsHom
import Definitions.hex_59.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFinitePoint
import Definitions.hex_a1.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LbIsoPullComp
import Definitions.hex_50.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeEquivOfSameCentre
import Definitions.hex_2c.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDiagEndIsMonHom
import Definitions.hex_4b.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CongModOfMkEq
import Definitions.hex_8a.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLabOntoAndKer
import Definitions.hex_55.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsLab
import Definitions.hex_0d.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LabelsLift
import Definitions.hex_c9.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralClosureStalkFibre
import Definitions.hex_9b.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimeEqOfNatCastEqZero
import Definitions.hex_81.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemOOfPowEqOne
import Definitions.hex_e8.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaFourierClassSumsMemIntegralClosureGalois
import Theorems.hex_09.hex_46.Thm_GlobalTheory_Poinc_ClassCore_cong_symm
import Theorems.hex_01.hex_d3.Thm_GlobalTheory_Poinc_ClassCore_cong_trans
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_38.hex_ef.Thm_Formalism_HC_Der_Rd_abel
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_c5.hex_0b.Thm_GlobalTheory_SW_Lev_cong_symm
import Theorems.hex_f8.hex_c9.Thm_GlobalTheory_SW_Lev_cong_trans
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.ClassCore
namespace GlobalTheory.Poinc.ClassCore
namespace IsSum
theorem _root_.solution {K X : Type} [NormedAddCommGroup K] [AddCommGroup X] {m : ℕ} {t : (Fin 8 → X) → K} {ν ν' : Fin 8 → X}
    {v v' : K} (h : IsSum m t ν v) (h' : IsSum m t ν' v') (hc : ∀ u, CongMod m (ν u) (ν' u)) : v = v' := by
  classical
  refine eq_of_norm_sub_le_zero (le_of_forall_pos_le_add fun δ hδ => ?_)
  obtain ⟨S₀, hS⟩ := h (δ / 2) (by positivity)
  obtain ⟨S₀', hS'⟩ := h' (δ / 2) (by positivity)
  let S := (S₀ ∪ S₀').filter fun μ => ∀ u, CongMod m (μ u) (ν u)
  have h1 := hS S (fun μ hμ => (Finset.mem_filter.1 hμ).2)
    (fun μ hμ hh => Finset.mem_filter.2 ⟨Finset.mem_union_left _ hμ, hh⟩)
  have h2 := hS' S (fun μ hμ u => cong_trans ((Finset.mem_filter.1 hμ).2 u) (hc u))
    (fun μ hμ hh => Finset.mem_filter.2 ⟨Finset.mem_union_right _ hμ, fun u => cong_trans (hh u) (cong_symm (hc u))⟩)
  have h3 : v - v' = (v - ∑ μ ∈ S, t μ) - (v' - ∑ μ ∈ S, t μ) := by abel
  rw [h3]
  linarith [norm_sub_le (v - ∑ μ ∈ S, t μ) (v' - ∑ μ ∈ S, t μ)]
end IsSum
end GlobalTheory.Poinc.ClassCore
