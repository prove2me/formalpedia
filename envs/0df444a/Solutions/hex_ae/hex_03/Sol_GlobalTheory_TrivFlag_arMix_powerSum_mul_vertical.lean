-- Prove2me | solution 1 for GlobalTheory.TrivFlag.arMix_powerSum_mul_vertical
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T07:09:50.873123+00:00
-- url     : https://prove2.me/submissions/f73c895a-36c9-439d-bd68-f2678f83a397

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_dd.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMonomialEqProd
import Definitions.hex_65.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ArTopTrue
import Definitions.hex_fb.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagAtOfLocalFlagStatement
import Definitions.hex_92.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalFlagRootSymbolsPrimeStatement
import Definitions.hex_98.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticMixedVolumeKillsDifference
import Theorems.hex_63.hex_38.Thm_GlobalTheory_TrivFlag_arIn_powerSum_mul_vertical
import Theorems.hex_14.hex_28.Thm_Formalism_L2_Col_GSD_Iso_dim_eq
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_aa.hex_29.Thm_GlobalTheory_AHWeil_dim_eq
import Theorems.hex_70.hex_53.Thm_GlobalTheory_FlagEmb_LeftInv_change
import Theorems.hex_5f.hex_74.Thm_GlobalTheory_FlagPts_dim_eq
import Theorems.hex_3f.hex_f0.Thm_GlobalTheory_KeyPow_IsKeyPow_dim_eq
import Theorems.hex_04.hex_28.Thm_GlobalTheory_LineNorm_Good_change
import Theorems.hex_e1.hex_03.Thm_GlobalTheory_LocLift_dim_eq
import Theorems.hex_19.hex_ef.Thm_GlobalTheory_LocM_FJ_GrTriv_IsVal_change
import Theorems.hex_fa.hex_fa.Thm_GlobalTheory_Mean4O_Setup_CoreWith_hm_eq
import Theorems.hex_5b.hex_aa.Thm_GlobalTheory_PelCoordPull_dim_eq
import Theorems.hex_62.hex_52.Thm_GlobalTheory_PosBaseChange_dim_eq
import Theorems.hex_b3.hex_5d.Thm_GlobalTheory_Published_ArCalc_arMix
import Theorems.hex_4e.hex_5e.Thm_GlobalTheory_Published_CycleHeights_arMix
import Theorems.hex_d5.hex_1b.Thm_GlobalTheory_SemiAbTorsionCount_dim_eq
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_00.hex_00.Thm_GlobalTheory_UU_PreU_dim_eq
import Theorems.hex_9d.hex_02.Thm_GlobalTheory_ZH_FormCount_dim_eq
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ArInt GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.VertForm GlobalTheory.TrivFlag GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.TrueCx
open scoped Classical
open MvPolynomial
open Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.Mean4 Formalism.BasicNotions.DV
namespace GlobalTheory.TrivFlag
theorem _root_.solution : Hypotheses2 → HypothesesH → ∀ (D : D7) (O : Setup D), O.Core → ∀ (Sx : Finset ℕ) (R : ℝ), 2 ≤ R → ∀ (p : ℕ), p.Prime → ∀ (τ : D.what₂.Tau) (k : ℕ), 1 ≤ k → ∀ (y : Rt D.what₂.Tau O.Y.N) (g : MvPolynomial (Vm D.what₂.Tau O.Y.N) ℝ), O.Y.arMix Sx R p (tagHT D.what₂.Tau _ (pk D _ τ k) * ((X (Sum.inl (false, y)) - X (Sum.inl (true, y))) * g)) = 0 := by
  intro h2 hH D O hO Sx R hR p hp τ k hk y g
  obtain ⟨x, P, h⟩ := hO
  change (arIn O.s O.Φ O.met.hm).arMix Sx R p _ = 0
  rw [h.hm_eq]
  exact arIn_powerSum_mul_vertical h2 hH O.s x O.Φ O.dim_eq Sx R hR p hp τ k hk y g
end GlobalTheory.TrivFlag
