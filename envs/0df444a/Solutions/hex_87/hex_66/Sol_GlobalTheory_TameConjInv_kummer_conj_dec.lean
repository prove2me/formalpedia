-- Prove2me | solution 1 for GlobalTheory.TameConjInv.kummer_conj_dec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T09:52:59.306277+00:00
-- url     : https://prove2.me/submissions/037f5d5c-a726-4de9-b125-a596d575c137

import Mathlib
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_87.hex_94.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_WeilDeligneParamMonodromyEqZeroIff
import Definitions.hex_8c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTameGenAtOfValuationSubring
import Definitions.hex_b1.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FixedOfPowFixed
import Definitions.hex_1d.hex_37.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InertiaTorsionQuotientConjInvariantDecomposition
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_79.hex_49.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_val_one
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_da.hex_74.Thm_Formalism_L2_SG_Pf_LatDictZ_Z5_val_one
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_4d.hex_06.Thm_Formalism_L2_Th1_C_JetSubstitutionLemmas_hs1
import Theorems.hex_8b.hex_dc.Thm_GlobalTheory_AnalyticHom_val_one
import Theorems.hex_79.hex_75.Thm_GlobalTheory_FlagBundle_Mat_map_mul
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_38.hex_4a.Thm_GlobalTheory_ZH_RatModel_val_one
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_cd.hex_93.Thm_WlocSk_HM_Grp_val_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_one



set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
open Pointwise
open GlobalTheory GlobalTheory.TameConjInv
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω]
variable [IsAlgClosure ℚ Ω]
namespace GlobalTheory.TameConjInv
theorem _root_.solution {l : ℕ} [Fact l.Prime] {n : ℕ} {w : Pl} {B : ValuationSubring Ω}
    (hB : IsPlaceOver B w) (hl : ((l : ℕ) : 𝓞 ℚ) ∉ w.asIdeal) (a : ℚˣ) {g s : G ℚ Ω}
    (hg1 : PadicInt.toZModPow n ((cycZ ℚ Ω l g : ℤ_[l]ˣ) : ℤ_[l]) = 1) (hs : s ∈ Ine (F := ℚ) B) :
    PadicInt.toZModPow n (GlobalTheory.WeilDeligne.kummer l a (g * s * g⁻¹)) =
      PadicInt.toZModPow n (GlobalTheory.WeilDeligne.kummer l a s) := by
  have h0 := GlobalTheory.WeilDeligne.kummer_mul l a g g⁻¹
  rw [mul_inv_cancel, GlobalTheory.WeilDeligne.kummer_one] at h0
  have hs1 := GlobalTheory.WeilDeligne.cycZ_of_mem_Ine hB hl hs
  have e : GlobalTheory.WeilDeligne.kummer l a (g * s * g⁻¹) =
      (cycZ ℚ Ω l g : ℤ_[l]) * GlobalTheory.WeilDeligne.kummer l a s := by
    rw [mul_assoc, GlobalTheory.WeilDeligne.kummer_mul, GlobalTheory.WeilDeligne.kummer_mul, hs1, Units.val_one, one_mul]
    linear_combination -h0
  rw [e, map_mul, hg1, one_mul]
end GlobalTheory.TameConjInv
