-- Prove2me | solution 1 for Formalism.MainNotions.CrystallineLiftingInputs.truncatedSeriesData.gamma_sub_of_frobenius_power
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T00:48:51.227689+00:00
-- url     : https://prove2.me/submissions/0fefb442-c0e2-4053-a2e8-c6368d5d64c2

import Definitions.hex_b9.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingInputs
import Definitions.hex_8f.hex_ef.Def_Formalism_SharpRestriction_LevelLetterCocycles_RelayGeneralCaseOfAdmissible
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Definitions.hex_38.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelClauseOfOpenTool
import Definitions.hex_71.hex_85.Def_Formalism_SharpRestriction_LevelLetterCocycles_CompleteOfPow
import Definitions.hex_70.hex_3d.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IntegerSpanGenerators
import Definitions.hex_3e.hex_62.Def_Formalism_SharpRestriction_LevelLetterCocycles_HermFlagUnipotentAnisotropicVectorSubMem
import Theorems.hex_2b.hex_cc.Thm_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_z_of_InI
import Theorems.hex_21.hex_bf.Thm_P2M_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_f___3efee2ae1018
import Theorems.hex_bb.hex_48.Thm_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_keyF
import Theorems.hex_d2.hex_81.Thm_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_sat
import Theorems.hex_9a.hex_f7.Thm_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_red
import Theorems.hex_18.hex_aa.Thm_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_L_sub
import Theorems.hex_89.hex_86.Thm_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_L_osmul
import Theorems.hex_84.hex_b1.Thm_P2M_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_L___cc6cd99a99ed
import Theorems.hex_dc.hex_3c.Thm_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_let_fix
import Theorems.hex_80.hex_cf.Thm_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_truncatedSeries_pow_shift
import Theorems.hex_fa.hex_5e.Thm_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_truncatedSeries_gamma_sub
import Theorems.hex_98.hex_d6.Thm_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_idempotent_smul_truncatedSeries
import Theorems.hex_4b.hex_6e.Thm_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_S_mem
import Theorems.hex_76.hex_c8.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_InFP_osmul
import Theorems.hex_ab.hex_3d.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_Pp_gen
import Theorems.hex_41.hex_ec.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_Pp_osmul
import Theorems.hex_8d.hex_2f.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_inMultiple_add
import Theorems.hex_9a.hex_0f.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_inMultiple_of_mem
import Theorems.hex_e9.hex_8f.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_inMultiple_sub
import Theorems.hex_e0.hex_21.Thm_P2M_Formalism_MainNotions_UnusedSlot80_PhiPowers__A_pow_mem_A__f49f42c0b392
import Theorems.hex_41.hex_86.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Relay2_InFP___3e6ca307442d
import Theorems.hex_a8.hex_5f.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Relay2_Pp___ca82efe52f20
import Theorems.hex_48.hex_55.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Relay2____pow_17f41cde73b2
import Theorems.hex_5c.hex_91.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Relay2__pow_smul_3413c69221d1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Classical
noncomputable section
open Classical
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.CrystallineLiftingInputs Formalism.MainNotions.CrystallineLiftingInputs.truncatedSeriesData
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br Formalism.MainNotions.UnusedSlot80.Relay2
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.CrystallineLiftingInputs.truncatedSeriesData
theorem _root_.solution [IsDomain O] (hR : Formalism.MainNotions.LiftingTheory.lifta_Ring W) (hsp : Formalism.MainNotions.ArcLiftingSetup.SATPcore W)
    (hA : Formalism.MainNotions.LiftingTheory.CaseA W)
    (h2 : ∀ j r : ℕ, ∃ u ∈ W.AΔ, ∃ u' ∈ W.AΔ, u * u' = 1 ∧
      ((W.φA ^ j) W.π₀) ^ r = u * W.π₀ ^ r * ∏ k ∈ Finset.range j, Formalism.MainNotions.LiftingTheory.pk W k ^ ((PD.p - 1) * r))
    (T : LocLat G Qp LL O) (hT : IsCrys PD T.ρ) (i : ZMod n) {j M X σ : ℕ} (hj : 1 ≤ j)
    {w z : W.DD T} (hw : Formalism.MainNotions.CrystallineLiftingInputs.InI W T i w) (hz : Formalism.MainNotions.CrystallineLiftingInputs.IsTrunc W T i j M X σ w z) :
    Formalism.MainNotions.ArcLiftingSetup.InFP W T i j (Formalism.MainNotions.CrystallineLiftingInputs.fMX W M X) (W.γ T z - z) := by
  obtain ⟨c, r, s, hc, hrs, hzd⟩ := hz
  set K0 := max M X + 1
  obtain ⟨t, a, ha, haΔ, hae⟩ := hc.2.2 K0
  obtain ⟨Gv, hGv, hred⟩ := red W hR T i hc hrs hzd t
  rw [truncatedSeries_pow_shift] at hred

  have hEl := idempotent_smul_truncatedSeries W T i K0 hw.1.1 fun y => (hc.2.1 y).1.1
  have hv : ((PD.p : ℕ) : O) ^ t • (W.γ T (E0 W T K0 w c) - E0 W T K0 w c) = W.π₀ ^ K0 • a := by
    rw [truncatedSeries_gamma_sub]; exact hae
  obtain ⟨ha', hva⟩ := let_fix W T i K0 ha haΔ (L_osmul W _ (L_sub W (L_γ W hEl) hEl)) hv

  obtain ⟨z', hz', hzw⟩ := z_of_InI W T i hw
  set S := ∑ y ∈ Finset.range K0, s y • ((W.φD T) ^ j) (c y)
  have hS := S_mem W hR T i hc hrs
  have hV : W.γ T z - z ∈ Formalism.MainNotions.ArcLiftingSetup.Pp W T i j := by
    have e : W.γ T z - z = ((PD.p : ℕ) : O) ^ σ • ((W.φD T) ^ j) (W.π₀ • z') - (W.γ T S - S) := by
      have g1 : W.γ T (((W.φD T) ^ j) w) = ((W.φD T) ^ j) (W.γ T w) := γ_φpow W T W.gam j w
      rw [hzd, ← hzw, map_sub, (W.γ T).map_smul, map_sub, g1, smul_sub]
      abel
    rw [e]
    refine (Formalism.MainNotions.ArcLiftingSetup.Pp W T i j).sub_mem (Pp_osmul W T i j _ _ ?_)
      ((Formalism.MainNotions.ArcLiftingSetup.Pp W T i j).sub_mem (Pp_γ W T i j S hS) hS)
    rw [φpow_smul]
    exact Pp_gen W T i j (Formalism.MainNotions.UnusedSlot80.PhiPowers.φA_pow_mem_AΔ W hR.πΔ j) hz'
  refine sat W hsp hA T hT i j M X hV (Formalism.MainNotions.CrystallineLiftingInputs.eY PD.p K0 + t) ?_
  have e2 : ((PD.p : ℕ) : O) ^ (Formalism.MainNotions.CrystallineLiftingInputs.eY PD.p K0 + t) • (W.γ T z - z) =
      ((PD.p : ℕ) : O) ^ σ • ((W.φD T) ^ j) (W.π₀ ^ K0 • ((letE i : LetA O n) • a)) +
        (W.γ T (Formalism.MainNotions.CrystallineLiftingInputs.fMX W M X • Gv) - Formalism.MainNotions.CrystallineLiftingInputs.fMX W M X • Gv) := by
    have g2 : W.γ T (((W.φD T) ^ j) (((PD.p : ℕ) : O) ^ t • E0 W T K0 w c)) =
        ((W.φD T) ^ j) (((PD.p : ℕ) : O) ^ t • W.γ T (E0 W T K0 w c)) := by
      rw [← (W.γ T).map_smul]; exact γ_φpow W T W.gam j _
    rw [smul_sub, ← (W.γ T).map_smul, hred, ← hva, map_add, (W.γ T).map_smul, g2, smul_sub (((PD.p : ℕ) : O) ^ t),
      map_sub, smul_sub]
    abel
  rw [e2]
  exact inMultiple_add W T i j _ (InFP_osmul W T i j _ _ (keyF W hR.πΔ h2 T i hj M X ha'))
    (inMultiple_sub W T i j _ (InFP_γ W T i j (f_γ W hR M X) (inMultiple_of_mem W T i j _ hGv)) (inMultiple_of_mem W T i j _ hGv))
end Formalism.MainNotions.CrystallineLiftingInputs.truncatedSeriesData
