-- Prove2me | solution 1 for GlobalTheory.HL.PrimVol.cont_primitive_tuples
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T15:50:25.814455+00:00
-- url     : https://prove2.me/submissions/af9d8907-68ab-4da8-bdfb-114657500b8e

import Mathlib
import Definitions.hex_12.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FractionFieldToGenericStalkAlgebraMapEq
import Definitions.hex_7e.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsHermND
import Definitions.hex_00.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ComplementReferenceCompactSubgroup
import Definitions.hex_59.hex_23.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_HermLat
import Definitions.hex_c3.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardPrimitiveTuplesHermitianGramModUniformizerStatement
import Definitions.hex_36.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrthonormalBasisAndOneOrbit
import Definitions.hex_bb.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsPrincipalIdealRingOfHenselian
import Definitions.hex_71.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CommensurableCosetUnionContentIndependentNonnegStatement
import Definitions.hex_9d.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RelIndexTupleLatticeHermitianLatticeUniformizerStatement
import Definitions.hex_29.hex_be.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PrimitiveTuplesHermitianGramCosetContent
import Theorems.hex_b7.hex_1b.Thm_GlobalTheory_HL_PrimVol_count_fibres
import Theorems.hex_f3.hex_03.Thm_GlobalTheory_HL_PrimVol_mem_hermLat
import Theorems.hex_c5.hex_60.Thm_GlobalTheory_HL_PrimVol_mem_mul_herm
import Theorems.hex_89.hex_ed.Thm_GlobalTheory_HL_PrimVol_mem_mul_tup
import Theorems.hex_6d.hex_0a.Thm_GlobalTheory_HL_PrimVol_smul_mem_lat
import Theorems.hex_2f.hex_77.Thm_GlobalTheory_HL_PrimVol_prim_add
import Theorems.hex_ad.hex_49.Thm_GlobalTheory_HL_PrimVol_gram_add
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_HL_PrimVol_fibre_card
import Theorems.hex_6d.hex_7c.Thm_GlobalTheory_HL_PrimVol_exists_residues
import Theorems.hex_c2.hex_1c.Thm_GlobalTheory_HL_PrimVol_one_add_unit
import Theorems.hex_d3.hex_ee.Thm_GlobalTheory_HL_PrimVol_exists_level
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_3e.hex_6e.Thm_GlobalTheory_GramCount_Prim_map
import Theorems.hex_c6.hex_bd.Thm_GlobalTheory_HL_SelfDual_orthonormal_basis_and_one_orbit
import Theorems.hex_79.hex_0f.Thm_GlobalTheory_T_card_primitive_tuples_hermitian_gram_mod_uniformizer
import Theorems.hex_15.hex_b8.Thm_GlobalTheory_T_commensurableCosetUnionContent_independent_nonneg
import Theorems.hex_2f.hex_84.Thm_GlobalTheory_T_relIndex_tupleLattice_hermitianLattice_uniformizer
import Theorems.hex_39.hex_27.Thm_GlobalTheory_UnramOrder_order_facts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks



set_option autoImplicit false
open ValuativeRel Formalism.MainNotions.S.Loc GlobalTheory.HL MeasureTheory
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.HL GlobalTheory.HL.PrimVol
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] (L : LocE F E)
namespace GlobalTheory.HL.PrimVol
theorem _root_.solution : ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F] {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] (L : LocE F E), ∀ (ϖ : 𝒪[F]), Irreducible ϖ → ∀ {n : ℕ} (Hm : Matrix (Fin n) (Fin n) E), IsHermND L Hm → ∀ Λs, IsSD L Hm Λs → ∀ m : ℕ, 2 * m + 3 ≤ n → ∀ B : Set (Matrix (Fin m) (Fin m) E), (∀ X ∈ B, X ∈ hermLat L m) → IsCO (hermLat L m) B → IsCO (tupLat L Λs m) {z : Fin m → Fin n → E | IsPrimT L Hm Λs z ∧ gramT L Hm z ∈ B} ∧ cont (hermLat L m) B ≤ 2 * cont (tupLat L Λs m) {z : Fin m → Fin n → E | IsPrimT L Hm Λs z ∧ gramT L Hm z ∈ B} ∧ cont (tupLat L Λs m) {z : Fin m → Fin n → E | IsPrimT L Hm Λs z ∧ gramT L Hm z ∈ B} ≤ 2 * cont (hermLat L m) B := by
  intro F _ _ _ _ _ E _ _ _ L ϖ hϖ n Hm hHm Λ hΛ m hmn B hB ⟨A, hA⟩
  obtain ⟨-, h2, -, -, h5, h6, h7, -⟩ := GlobalTheory.UnramOrder.order_facts L ϖ hϖ
  have hcj : ∀ x ∈ L.O, L.cj x ∈ L.O := fun x hx => (h2 x hx).1
  obtain ⟨j, hj, hjA⟩ := exists_level L ϖ hϖ A hA.1
  obtain ⟨hT, hH⟩ := GlobalTheory.T.relIndex_tupleLattice_hermitianLattice_uniformizer L ϖ hϖ Hm hHm Λ hΛ m j
  obtain ⟨b, hb, hbΛ⟩ := (GlobalTheory.HL.SelfDual.orthonormal_basis_and_one_orbit L Hm hHm).1 Λ hΛ
  have hu := one_add_unit L ϖ hϖ hj
  have hq : resQ ϖ ≠ 0 := by omega
  have hp : algebraMap F E ((ϖ : F) ^ j) ∈ L.O := (h5 _).2 (ϖ ^ j).2
  have hp' : IsUnit (algebraMap F E ((ϖ : F) ^ j)) :=
    (IsUnit.mk0 _ (pow_ne_zero _ (fun h => hϖ.ne_zero (Subtype.ext h)))).map _
  have hc : L.cj (algebraMap F E ((ϖ : F) ^ j)) = algebraMap F E ((ϖ : F) ^ j) := L.cj.commutes _
  obtain ⟨R, hR, hR'⟩ := exists_residues L hp (by rw [h6]; exact pow_ne_zero _ hq)
  have hD := fun G hG hG' => GlobalTheory.T.card_primitive_tuples_hermitian_gram_mod_uniformizer L ϖ hϖ n m j hmn hj G hG hG' R hR hR' _ rfl
  generalize algebraMap F E ((ϖ : F) ^ j) = p at *
  have hHle : (hermLat L m).map (DistribMulAction.toAddMonoidHom _ p) ≤ hermLat L m := by
    intro X hX
    obtain ⟨h1, h3⟩ := (mem_mul_herm L hp' hc _).1 hX
    refine (mem_hermLat L _).2 ⟨h1, fun a a' => ?_⟩
    obtain ⟨c, hc, hc'⟩ := h3 a a'
    exact hc' ▸ L.O.mul_mem hp hc
  have hTle : (tupLat L Λ m).map (DistribMulAction.toAddMonoidHom _ p) ≤ tupLat L Λ m := by
    intro t ht
    obtain ⟨w, hw, rfl⟩ := (mem_mul_tup L Λ p _).1 ht
    exact fun a _ => smul_mem_lat L hp (hw a)
  have hH0 : ((hermLat L m).map (DistribMulAction.toAddMonoidHom _ p)).relIndex (hermLat L m) ≠ 0 := by
    rw [hH]; exact pow_ne_zero _ hq
  have hGH : GoodSub (hermLat L m) ((hermLat L m).map (DistribMulAction.toAddMonoidHom _ p)) B := by
    refine (GlobalTheory.T.commensurableCosetUnionContent_independent_nonneg _ B).2.1 A _ hA hjA ?_
    exact AddSubgroup.relIndex_ne_zero_trans hH0 hA.2.1
  have hg : ∀ z z', IsPrimT L Hm Λ z → IsPrimT L Hm Λ z' →
      z - z' ∈ (tupLat L Λ m).map (DistribMulAction.toAddMonoidHom _ p) →
      gramT L Hm z - gramT L Hm z' ∈ (hermLat L m).map (DistribMulAction.toAddMonoidHom _ p) := by
    intro z z' _ hz' hzz
    obtain ⟨w, hw, hw'⟩ := (mem_mul_tup L Λ p _).1 hzz
    rw [sub_eq_iff_eq_add'] at hw'
    rw [hw']
    exact gram_add L hHm.1 hΛ hp hp' hc hz'.1 hw
  obtain ⟨c1, c2, c3⟩ := count_fibres ((tupLat L Λ m).map (DistribMulAction.toAddMonoidHom _ p))
    ((hermLat L m).map (DistribMulAction.toAddMonoidHom _ p)) (IsPrimT L Hm Λ) (gramT L Hm) B
    ((resQ ϖ : ℝ) ^ (j * (2 * n * m - m ^ 2))) hGH.2.2.1 hGH.2.2.2 hg (by
      intro G hG
      obtain ⟨g1, g2⟩ := (mem_hermLat L G).1 (hB G hG)
      obtain ⟨f1, f2⟩ := fibre_card L hHm.1 hΛ hcj hp hp' hc hu b hb hbΛ R hR hR' g1 _ rfl _ rfl
      rw [f2]
      exact ⟨f1, hD G g1 g2⟩)
  have hGT : GoodSub (tupLat L Λ m) ((tupLat L Λ m).map (DistribMulAction.toAddMonoidHom _ p))
      {z : Fin m → Fin n → E | IsPrimT L Hm Λ z ∧ gramT L Hm z ∈ B} := by
    refine ⟨by rw [hT]; exact pow_ne_zero _ hq,
      by rw [AddSubgroup.relIndex_eq_one.2 hTle]; exact one_ne_zero, ?_, c1⟩
    rintro z ⟨hz, hzB⟩ t ht
    obtain ⟨w, hw, rfl⟩ := (mem_mul_tup L Λ p _).1 ht
    refine ⟨prim_add L hΛ hcj hp hu hz hw, ?_⟩
    simpa using hGH.2.2.1 _ hzB _ (gram_add L hHm.1 hΛ hp hp' hc hz.1 hw)
  refine ⟨⟨_, hGT⟩, ?_⟩
  rw [(GlobalTheory.T.commensurableCosetUnionContent_independent_nonneg _ _).1 _ hGT, (GlobalTheory.T.commensurableCosetUnionContent_independent_nonneg _ _).1 _ hGH, relVol, relVol, hT, hH,
    AddSubgroup.relIndex_eq_one.2 hTle, AddSubgroup.relIndex_eq_one.2 hHle]
  have he : 2 * n * m * j = j * (2 * n * m - m ^ 2) + m ^ 2 * j := by
    have : m ^ 2 ≤ 2 * n * m := by nlinarith
    rw [mul_comm (m ^ 2) j, ← mul_add, Nat.sub_add_cancel this, mul_comm]
  rw [he]
  push_cast
  rw [pow_add]
  have hq' : (0 : ℝ) < resQ ϖ := by exact_mod_cast Nat.pos_of_ne_zero hq
  have q1 := pow_pos hq' (j * (2 * n * m - m ^ 2))
  have q2 := pow_pos hq' (m ^ 2 * j)
  generalize (resQ ϖ : ℝ) ^ (j * (2 * n * m - m ^ 2)) = Q at *
  generalize (resQ ϖ : ℝ) ^ (m ^ 2 * j) = Q' at *
  constructor
  · field_simp
    linarith
  · field_simp
    linarith
end GlobalTheory.HL.PrimVol
