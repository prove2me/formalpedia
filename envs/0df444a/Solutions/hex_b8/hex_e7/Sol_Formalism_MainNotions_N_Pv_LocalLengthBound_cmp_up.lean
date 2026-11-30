-- Prove2me | solution 1 for Formalism.MainNotions.N.Pv.LocalLengthBound.cmp_up
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:19:40.72633+00:00
-- url     : https://prove2.me/submissions/96d3ef90-90f1-44f9-a639-94fc2ff59bc4

import Definitions.hex_70.hex_cd.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_FrobeniusUniformizerPowDvd
import Definitions.hex_f5.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationPullbackOfRingCondition
import Definitions.hex_8f.hex_ef.Def_Formalism_SharpRestriction_LevelLetterCocycles_RelayGeneralCaseOfAdmissible
import Definitions.hex_21.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_CmpOfMemX
import Theorems.hex_ef.hex_bd.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_cmpD_zero
import Theorems.hex_2b.hex_3c.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_cc_Q
import Theorems.hex_27.hex_56.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_aself_comm
import Theorems.hex_88.hex_9a.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_letter_phi
import Theorems.hex_31.hex_ff.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_mem_Nl
import Theorems.hex_c2.hex_55.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_of_mem_Nl
import Theorems.hex_a7.hex_c9.Thm_Formalism_CL_CSharpG_key
import Theorems.hex_8e.hex_24.Thm_Formalism_CL_key
import Theorems.hex_02.hex_32.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_cmpD_add
import Theorems.hex_ca.hex_61.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_cmpD_mem_NDl
import Theorems.hex_a2.hex_7b.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_cmpD_osmul
import Theorems.hex_15.hex_cd.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_cmpD_smul_letter
import Theorems.hex_37.hex_69.Thm_Formalism_MainNotions_UnusedSlot80_ArcF_cmpD_of_mem
import Theorems.hex_96.hex_c8.Thm_Formalism_MainNotions_UnusedSlot80_ArcF_p_ne_zero
import Theorems.hex_98.hex_b5.Thm_Formalism_MainNotions_WachCoordinates_Br_Inv1_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Pv Formalism.MainNotions.N.Pv.LocalLengthBound
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc PowerSeries
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
variable (W : LocWach PD LL O v n) (T : LocLat G Qp LL O)
namespace Formalism.MainNotions.N.Pv.LocalLengthBound
theorem _root_.solution [IsDomain O] (hs : W.s = 1) (h3 : Formalism.MainNotions.DeltaInvariantLattices.p3 W T)
    (hmod : Formalism.MainNotions.DeltaInvariantLattices.wachModuleOverLetters W T W.π₀) {c : ZMod n} {h' η' : ℕ}
    (hU : ∀ y ∈ W.Nl T (c - 1), W.Q ^ h' • y ∈ Formalism.MainNotions.DeltaInvariantLattices.φspan W T (W.Nl T (c - 1 - 1)))
    (hM' : ∀ z ∈ W.Nl T (c - 1 - 1), W.Q ^ η' • W.φD T z ∈ W.N T) {y : W.DD T}
    (hy : y ∈ Formalism.MainNotions.RamifiedCoefficientChains.S9.NDl W T (c - 1)) :
    ∃ y₂ ∈ Formalism.MainNotions.RamifiedCoefficientChains.S9.NDl W T (c - 1 - 1), (PD.p : LL) ^ h' • Formalism.MainNotions.ArcLiftingSetup.cmpD W T y =
      φVB PD (LL := LL) (V := T.V) (Formalism.MainNotions.ArcLiftingSetup.cmpD W T y₂) := by
  have hy' : y ∈ W.N T ∧ Formalism.MainNotions.CrystallineLiftingInputs.DL W T (c - 1) y := hy
  have hsp := hU y (mem_Nl W T hy'.1 hy'.2.1)
  have key : ∀ z ∈ Formalism.MainNotions.DeltaInvariantLattices.φspan W T (W.Nl T (c - 1 - 1)),
      (letE (c - 1) : LetA O n) • z = z ∧ W.Q ^ η' • z ∈ W.N T ∧
      ∃ y₂ ∈ Formalism.MainNotions.RamifiedCoefficientChains.S9.NDl W T (c - 1 - 1), Formalism.MainNotions.ArcLiftingSetup.cmpD W T (W.Q ^ η' • z) =
        (PD.p : LL) ^ η' • φVB PD (LL := LL) (V := T.V) (Formalism.MainNotions.ArcLiftingSetup.cmpD W T y₂) := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨x, hxNl, rfl⟩ := hz
      obtain ⟨hxN, hxl⟩ := of_mem_Nl W T hxNl
      have hw := hM' x hxNl
      obtain ⟨x', hx', ex⟩ := cmpD_mem_NDl W T (c - 1 - 1) hmod hxN hxl
      refine ⟨letter_phi W T (c - 1) hxl, hw, x', hx', ?_⟩
      rw [Formalism.MainNotions.UnusedSlot80.ArcF.cmpD_of_mem W T hw, ← ex, Formalism.MainNotions.UnusedSlot80.ArcF.cmpD_of_mem W T hxN]
      exact h3.2.2 ⟨x, hxN⟩ η' hw
    | zero =>
      refine ⟨smul_zero _, by rw [smul_zero]; exact (W.N T).zero_mem, 0,
        (Formalism.MainNotions.RamifiedCoefficientChains.S9.NDl W T (c - 1 - 1)).zero_mem, ?_⟩
      rw [smul_zero, cmpD_zero W T, map_zero, smul_zero]
    | add z₁ z₂ _ _ h₁ h₂ =>
      obtain ⟨hl₁, hN₁, y₁, hy₁, e₁⟩ := h₁
      obtain ⟨hl₂, hN₂, y₂, hy₂, e₂⟩ := h₂
      have hy₁' : y₁ ∈ W.N T ∧ Formalism.MainNotions.CrystallineLiftingInputs.DL W T (c - 1 - 1) y₁ := hy₁
      have hy₂' : y₂ ∈ W.N T ∧ Formalism.MainNotions.CrystallineLiftingInputs.DL W T (c - 1 - 1) y₂ := hy₂
      refine ⟨by rw [smul_add, hl₁, hl₂], by rw [smul_add]; exact (W.N T).add_mem hN₁ hN₂, y₁ + y₂,
        (Formalism.MainNotions.RamifiedCoefficientChains.S9.NDl W T (c - 1 - 1)).add_mem hy₁ hy₂, ?_⟩
      rw [smul_add, cmpD_add W T hN₁ hN₂, e₁, e₂, cmpD_add W T hy₁'.1 hy₂'.1, map_add, smul_add]
    | smul a z _ h =>
      obtain ⟨hl, hN, y₂, hy₂, e⟩ := h
      have hy₂' : y₂ ∈ W.N T ∧ Formalism.MainNotions.CrystallineLiftingInputs.DL W T (c - 1 - 1) y₂ := hy₂
      have ec : W.Q ^ η' • (a • z) = a • (W.Q ^ η' • z) := aself_comm W T _ _ _
      have hlw : (letE (c - 1) : LetA O n) • (W.Q ^ η' • z) = W.Q ^ η' • z := by
        rw [aself_comm W T, hl]
      refine ⟨by rw [aself_comm W T, hl], ec ▸ (W.N T).smul_mem a hN,
        PowerSeries.constantCoeff (a (c - 1)) • y₂,
        (Formalism.MainNotions.RamifiedCoefficientChains.S9.NDl W T (c - 1 - 1)).smul_mem _ hy₂, ?_⟩
      rw [ec, cmpD_smul_letter W T (c - 1) a hN hlw, e, cmpD_osmul W T _ hy₂'.1, map_smul, smul_comm]
  obtain ⟨-, hN, y₂, hy₂, e⟩ := key _ hsp
  refine ⟨y₂, hy₂, ?_⟩
  have h2 : Formalism.MainNotions.ArcLiftingSetup.cmpD W T (W.Q ^ η' • (W.Q ^ h' • y)) =
      (PD.p : LL) ^ η' • ((PD.p : LL) ^ h' • Formalism.MainNotions.ArcLiftingSetup.cmpD W T y) := by
    rw [smul_smul, ← pow_add, cmpD_smul_letter W T (c - 1) _ hy'.1 hy'.2.1, Pi.pow_apply, map_pow,
      cc_Q W hs, map_pow, map_natCast, pow_add, mul_smul]
  rw [e] at h2
  exact ((smul_right_injective _ (pow_ne_zero η' (Formalism.MainNotions.UnusedSlot80.ArcF.p_ne_zero W))) h2).symm
end Formalism.MainNotions.N.Pv.LocalLengthBound
