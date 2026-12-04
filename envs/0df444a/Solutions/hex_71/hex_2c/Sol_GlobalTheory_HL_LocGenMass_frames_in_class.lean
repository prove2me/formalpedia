-- Prove2me | solution 1 for GlobalTheory.HL.LocGenMass.frames_in_class
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T19:05:25.590365+00:00
-- url     : https://prove2.me/submissions/0ba951a3-a579-48a7-b7c8-53bf16ac0263

import Mathlib
import Definitions.hex_d8.hex_5a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsTermOver
import Definitions.hex_7e.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsHermND
import Definitions.hex_00.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ComplementReferenceCompactSubgroup
import Definitions.hex_5b.hex_88.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GgNone
import Definitions.hex_2e.hex_36.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianTotalMassLeGenericMass
import Definitions.hex_e6.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MassOrbitClass
import Definitions.hex_a5.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermOverRelationUniqueness
import Definitions.hex_3c.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermOverFrameCoordinates
import Definitions.hex_93.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermsCorrespond
import Definitions.hex_f9.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FramePairCoordinatesLocalHeightEqResidueCard
import Definitions.hex_00.hex_30.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FramePairCoordinatesTransportUnitaryMass
import Definitions.hex_8b.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianFrameClassesTotalWeightLe
import Definitions.hex_90.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SelfDualLatticeUnipotentTranslateStandard
import Definitions.hex_8f.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemPerpSpan
import Definitions.hex_40.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianDoubleCosetTermBasicFacts
import Definitions.hex_fb.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MassClassEqWeightCount
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_2f.hex_57.Thm_GlobalTheory_CongGrp_cT_mul
import Theorems.hex_ef.hex_3f.Thm_GlobalTheory_CongGrp_cT_one
import Theorems.hex_82.hex_7d.Thm_GlobalTheory_CongTrans_cT_mul
import Theorems.hex_31.hex_f3.Thm_GlobalTheory_CongTrans_cT_one
import Theorems.hex_3e.hex_6e.Thm_GlobalTheory_GramCount_Prim_map
import Theorems.hex_1b.hex_d2.Thm_GlobalTheory_HL_CoordDatum_stab_eq
import Theorems.hex_82.hex_30.Thm_GlobalTheory_HL_CoordDatum_transport
import Theorems.hex_d9.hex_05.Thm_GlobalTheory_HL_CoordExist_exists_coord
import Theorems.hex_05.hex_f8.Thm_GlobalTheory_HL_CoordInnerFst_transport
import Theorems.hex_11.hex_86.Thm_GlobalTheory_HL_CoordInnerSnd_transport
import Theorems.hex_9a.hex_ba.Thm_GlobalTheory_HL_CoordMass_transport
import Theorems.hex_dc.hex_cc.Thm_GlobalTheory_HL_CoordUnip_transport
import Theorems.hex_89.hex_cc.Thm_GlobalTheory_HL_FrameOnto_unipotent_onto
import Theorems.hex_ef.hex_19.Thm_GlobalTheory_HL_FrameStab_stab_eq
import Theorems.hex_5e.hex_de.Thm_GlobalTheory_HL_GoodClass_UnitIn_mul
import Theorems.hex_a4.hex_14.Thm_GlobalTheory_HL_GoodClass_UpU_inv
import Theorems.hex_e8.hex_c7.Thm_GlobalTheory_HL_GoodClass_UpU_mul
import Theorems.hex_6b.hex_c6.Thm_GlobalTheory_HL_GoodClass_cT_mul
import Theorems.hex_0d.hex_e0.Thm_GlobalTheory_HL_HermJacobian_cT_mul
import Theorems.hex_8d.hex_67.Thm_GlobalTheory_HL_HermJacobian_exists_coord
import Theorems.hex_c8.hex_de.Thm_GlobalTheory_HL_PairingClass_IntM_mul
import Theorems.hex_2c.hex_ae.Thm_GlobalTheory_HL_PairingClass_Tied_inv
import Theorems.hex_2a.hex_d2.Thm_GlobalTheory_HL_PairingClass_Tied_mul
import Theorems.hex_00.hex_79.Thm_GlobalTheory_HL_PairingClass_UT_inv
import Theorems.hex_ee.hex_15.Thm_GlobalTheory_HL_PairingClass_UT_mul
import Theorems.hex_59.hex_2a.Thm_GlobalTheory_HL_PairingClass_Zhat_act
import Theorems.hex_88.hex_2a.Thm_GlobalTheory_HL_PairingClass_act_act
import Theorems.hex_4c.hex_1d.Thm_GlobalTheory_HL_PairingClass_cT_mul
import Theorems.hex_13.hex_6e.Thm_GlobalTheory_HL_PairingClass_cT_one
import Theorems.hex_e0.hex_48.Thm_GlobalTheory_HL_PairingClass_map_act
import Theorems.hex_2a.hex_fb.Thm_GlobalTheory_HL_PairingClass_pull
import Theorems.hex_30.hex_ea.Thm_GlobalTheory_HL_PairingClass_tied_iff_span
import Theorems.hex_0d.hex_1d.Thm_GlobalTheory_HL_StabConj_Rep_mul
import Theorems.hex_48.hex_6c.Thm_GlobalTheory_HL_TracePart_cT_mul
import Theorems.hex_8a.hex_86.Thm_GlobalTheory_HL_TracePart_cT_one
import Theorems.hex_a2.hex_7b.Thm_GlobalTheory_PrimScale_cT_mul
import Theorems.hex_3a.hex_c9.Thm_GlobalTheory_PrimScale_cT_one
import Theorems.hex_fa.hex_99.Thm_GlobalTheory_ThickLevel_cT_mul
import Theorems.hex_e6.hex_1e.Thm_GlobalTheory_ThickOrbit_cT_mul
import Theorems.hex_c9.hex_41.Thm_GlobalTheory_ThickOrbit_cT_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks



set_option autoImplicit false
open ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc GlobalTheory.HL
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.HL GlobalTheory.HL.LocGenMass
open GlobalTheory.HL.PairingClass
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {V : Type} [AddCommGroup V] [Module E V]
namespace GlobalTheory.HL.LocGenMass
theorem _root_.solution (M : Model F E) (hM : M.OK) (H : HermSp M V) (r k : ℕ) (P : LocNG.FPair H r)
    (hrk : Module.finrank E V = k + 2 * r + 1) (hP : P.RelG (LocNG.theta M))
    (d₁ : LocNG.Datum P) (t₁ : Term V M r) (ht₁ : LocNG.IsTermOver P d₁ t₁)
    (f f' : Fin (r + 1) → V) (hf : ∃ n ∈ P.A.N, f = fun b => n (P.A.f b))
    (hf' : ∃ n' ∈ P.B.N, f' = fun b => n' (P.B.f b))
    (Y0 : Matrix (Fin (r + 1)) (Fin (r + 1)) E) (c1 : Set (Matrix (Fin (r + 1)) (Fin (r + 1)) E))
    (hc1 : c1 = {Y | ∃ A A' : Matrix (Fin (r + 1)) (Fin (r + 1)) E, ((∀ a b, b < a → A a b = 0) ∧ (∀ a, A a a = 1) ∧ ∀ a b, A a b ∈ M.L.O) ∧ ((∀ a b, b < a → A' a b = 0) ∧ (∀ a, A' a a = 1) ∧ ∀ a b, A' a b ∈ M.L.O) ∧ (∀ a b, A a b - A' a b ∈ Submodule.span M.L.O {algebraMap F E (LocNG.theta M)}) ∧ Y = (A.transpose.map M.L.cj) * Y0 * A'}) (hZ1 : H.Zhat t₁.f t₁.f' ∈ c1) (hZ : H.Zhat f f' ∈ c1) :
    ∃ s ∈ P.St, ∃ A A' : Matrix (Fin (r + 1)) (Fin (r + 1)) E,
      Tied M.L.O (algebraMap F E (LocNG.theta M)) A A' ∧
      f = act (fun i => s (t₁.f i)) A ∧ f' = act (fun i => s (t₁.f' i)) A' := by
  have := hM.loc
  have := hM.char0
  obtain ⟨S, ⟨c⟩⟩ := CoordExist.exists_coord M hM H r k P hrk hP
  obtain ⟨-, hN, hN', hSt, -⟩ := CoordUnip.transport M hM H r k P S c
  obtain ⟨on, on', -⟩ := FrameOnto.unipotent_onto M.L r k S
  obtain ⟨-, stab⟩ := FrameStab.stab_eq M.L r k S
  have hmem : ∀ Y, Y ∈ c1 ↔ ∃ A A', Tied M.L.O (algebraMap F E (LocNG.theta M)) A A' ∧
      Y = cT M.L A * Y0 * A' := by
    intro Y
    rw [hc1]
    constructor
    · rintro ⟨A, A', h1, h2, h3, h4⟩
      exact ⟨A, A', (tied_iff_span _ _ _ _).1 ⟨h1, h2, h3⟩, h4⟩
    · rintro ⟨A, A', h, h4⟩
      obtain ⟨h1, h2, h3⟩ := (tied_iff_span _ _ _ _).2 h
      exact ⟨A, A', h1, h2, h3, h4⟩
  have hfr : ∀ g g' : Fin (r + 1) → V, (∃ n ∈ P.A.N, g = fun b => n (P.A.f b)) →
      (∃ n' ∈ P.B.N, g' = fun b => n' (P.B.f b)) →
      ∃ u u' : Matrix (Fin (r + 1)) (Fin (r + 1)) E, UT u ∧ UT u' ∧ g = act P.A.f u ∧ g' = act P.B.f u' := by
    rintro g g' ⟨n, hn, e⟩ ⟨n', hn', e'⟩
    obtain ⟨u, hu, h⟩ := on _ ((hN n).1 hn)
    obtain ⟨u', hu', h'⟩ := on' _ ((hN' n').1 hn')
    exact ⟨u, u', hu, hu', e.trans (pull c n _ _ c.f_eq u h), e'.trans (pull c n' _ _ c.f'_eq u' h')⟩
  have hZ0 : S.Zh = H.Zhat P.A.f P.B.f := by
    ext a b
    simp only [Frames.Zh, HermSp.Zhat, Matrix.of_apply, c.f_eq, c.f'_eq, c.h_eq]
  obtain ⟨a₁, a₁', ha₁, e₁⟩ := (hmem _).1 hZ1
  obtain ⟨a, a', ha, e⟩ := (hmem _).1 hZ
  obtain ⟨b₁, b₁', hb₁, p1, -, p1', -⟩ := ha₁.inv
  have hA := hb₁.mul ha
  have eZ : H.Zhat f f' = cT M.L (b₁ * a) * H.Zhat t₁.f t₁.f' * (b₁' * a') := by
    have : cT M.L (b₁ * a) * H.Zhat t₁.f t₁.f' * (b₁' * a') =
        cT M.L (a₁ * b₁ * a) * Y0 * (a₁' * b₁' * a') := by
      simp only [e₁, cT_mul, mul_assoc]
    rw [this, p1, p1', one_mul, one_mul, e]
  generalize b₁ * a = A at hA eZ
  generalize b₁' * a' = A' at hA eZ
  obtain ⟨B, B', hB, q1, q2, q1', q2'⟩ := hA.inv
  obtain ⟨-, -, ⟨n₁, hn₁, e₁f, -⟩, ⟨n₁', hn₁', e₁f', -⟩, -⟩ := ht₁
  obtain ⟨u₁, u₁', hu₁, hu₁', f₁, f₁'⟩ := hfr _ _ ⟨n₁, hn₁, e₁f⟩ ⟨n₁', hn₁', e₁f'⟩
  obtain ⟨u, u', hu, hu', f₀, f₀'⟩ := hfr _ _ hf hf'
  obtain ⟨v, hv, w1, w2, -⟩ := hu₁.inv
  obtain ⟨v', hv', w1', w2', -⟩ := hu₁'.inv
  rw [f₀, f₀', f₁, f₁', Zhat_act, Zhat_act, ← hZ0] at eZ
  have key : cT M.L (u * B * v) * S.Zh * (u' * B' * v') = S.Zh := by
    have h1 : cT M.L (u * B * v) * S.Zh * (u' * B' * v') =
        cT M.L (B * v) * (cT M.L u * S.Zh * u') * (B' * v') := by
      simp only [cT_mul, mul_assoc]
    have h2 : cT M.L (B * v) * (cT M.L A * (cT M.L u₁ * S.Zh * u₁') * A') * (B' * v') =
        cT M.L (u₁ * (A * B) * v) * S.Zh * (u₁' * (A' * B') * v') := by
      simp only [cT_mul, mul_assoc]
    rw [h1, eZ, h2, q1, q1', mul_one, mul_one, w1, w1', cT_one, one_mul, mul_one]
  obtain ⟨h, hh, g1, g2⟩ := (stab _ _ ((hu.mul hB.1).mul hv) ((hu'.mul hB.2.1).mul hv')).1 key
  obtain ⟨s, rfl⟩ := c.grp.surjective h
  have k1 := pull c s _ _ c.f_eq _ g1
  have k2 := pull c s _ _ c.f'_eq _ g2
  refine ⟨s, (hSt s).2 hh, A, A', hA, ?_, ?_⟩
  · rw [f₀, f₁, map_act, k1, act_act, act_act]
    congr 1
    have : u * B * v * (u₁ * A) = u * (B * (v * u₁) * A) := by simp only [mul_assoc]
    rw [this, w2, mul_one, q2, mul_one]
  · rw [f₀', f₁', map_act, k2, act_act, act_act]
    congr 1
    have : u' * B' * v' * (u₁' * A') = u' * (B' * (v' * u₁') * A') := by simp only [mul_assoc]
    rw [this, w2', mul_one, q2', mul_one]
end GlobalTheory.HL.LocGenMass
