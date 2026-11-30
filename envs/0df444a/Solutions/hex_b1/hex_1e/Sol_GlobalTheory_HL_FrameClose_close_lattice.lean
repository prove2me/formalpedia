-- Prove2me | solution 1 for GlobalTheory.HL.FrameClose.close_lattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T16:24:27.491397+00:00
-- url     : https://prove2.me/submissions/0560943e-d7ea-4a41-8c10-c43183ce150f

import Mathlib
import Definitions.hex_12.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FractionFieldToGenericStalkAlgebraMapEq
import Definitions.hex_6e.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PsiEDef
import Definitions.hex_7e.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsHermND
import Definitions.hex_00.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ComplementReferenceCompactSubgroup
import Definitions.hex_e7.hex_b4.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GFrames
import Definitions.hex_d1.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BasisOfIsCompl
import Definitions.hex_fb.hex_19.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SpanToLePerp
import Definitions.hex_7d.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FramesCommonStabiliserEqPairingMatrixStabiliser
import Definitions.hex_54.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalExtend
import Definitions.hex_32.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsIntegralOfQuad
import Definitions.hex_70.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitriangularCloseToOneInverseCloseStatement
import Definitions.hex_75.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PairingConjInverseAdjointCloseToOneStatement
import Definitions.hex_ef.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemMaximalCompactOfIntegralStatement
import Definitions.hex_57.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalPairingMatrixInvMulSelfStatement
import Definitions.hex_d8.hex_34.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GlobalFramesJointGramInvMulSelfStatement
import Definitions.hex_0c.hex_59.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsCommonDenominatorForHermitianLatticeDataStatement
import Definitions.hex_32.hex_20.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CloseOnCompletedLatticeOfCloseOnFramesStatement
import Definitions.hex_d2.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntCastIsUnitCompletionAlmostAllPlacesStatement
import Definitions.hex_e1.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrameMatrixCloseGivesLatticeCloseIntegral
import Theorems.hex_86.hex_d1.Thm_GlobalTheory_HL_FrameClose_algebraMap_mem
import Theorems.hex_99.hex_e2.Thm_GlobalTheory_HL_FrameClose_inv_mem
import Theorems.hex_e7.hex_81.Thm_GlobalTheory_HL_FrameClose_loc_close
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_8c.Thm_GlobalTheory_HL_PlacesInt_integers_local
import Theorems.hex_e9.hex_59.Thm_GlobalTheory_HL_RatExt_rational_extend
import Theorems.hex_1f.hex_55.Thm_GlobalTheory_T_close_on_completed_lattice_of_close_on_frames
import Theorems.hex_b3.hex_64.Thm_GlobalTheory_T_exists_common_denominator_for_hermitian_lattice_data
import Theorems.hex_6e.hex_18.Thm_GlobalTheory_T_globalFrames_joint_gram_inv_mul_self
import Theorems.hex_1a.hex_62.Thm_GlobalTheory_T_intCast_isUnit_completion_almost_all_places
import Theorems.hex_22.hex_5b.Thm_GlobalTheory_T_rationalPairingMatrix_inv_mul_self
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks



set_option autoImplicit false
open ValuativeRel Formalism.MainNotions.S.Loc GlobalTheory.HL NumberField IsDedekindDomain
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.HL GlobalTheory.HL.FrameClose
namespace GlobalTheory.HL.FrameClose
theorem _root_.solution : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {sig : E →ₐ[F] E} (A : Places F E sig), ∀ (r k : ℕ) (G : GFrames A r k), ∀ Λ : G.Lt, Submodule.IsLattice E Λ → ∃ d : ∀ p, (A.loc p).Fp, (∀ p, d p ≠ 0) ∧ {p | ¬ ∃ u : (𝒪[(A.loc p).Fp])ˣ, ((u : 𝒪[(A.loc p).Fp]) : (A.loc p).Fp) = d p}.Finite ∧ ∀ p (c0 : (A.loc p).Fp) (h : (G.S p).GLV) (M : Matrix (Fin (r + 1)) (Fin (r + 1)) (A.loc p).Ep), c0 ≠ 0 → c0 ∈ 𝒪[(A.loc p).Fp] → h ∈ (G.S p).St → (∀ j, h (A.bc p (G.f j)) = ∑ i, M i j • A.bc p (G.f i)) → (∀ i j, ∃ o ∈ (A.L p).O, (M - 1) i j = algebraMap (A.loc p).Fp (A.loc p).Ep (c0 * d p) * o) → h ∈ (G.S p).K0 ∧ ∀ x ∈ A.lat p Λ, ∃ y ∈ A.lat p Λ, h x - x = algebraMap (A.loc p).Fp (A.loc p).Ep c0 • y := by
  intro F E _ _ _ _ _ sig A r k G Λ hΛ
  have hZinv := GlobalTheory.T.rationalPairingMatrix_inv_mul_self A r k G
  have hΓinv := GlobalTheory.T.globalFrames_joint_gram_inv_mul_self A r k G
  obtain ⟨D, hD0, hDv, hDpair, hDg⟩ := GlobalTheory.T.exists_common_denominator_for_hermitian_lattice_data
    (Sum.elim (fun ab : Fin (r + 1) × Fin (r + 1) => G.Zh ab.1 ab.2)
      (Sum.elim (fun ab : Fin (r + 1) × Fin (r + 1) => G.Zh⁻¹ ab.1 ab.2)
        (fun kl : (Fin (r + 1) ⊕ Fin (r + 1)) × (Fin (r + 1) ⊕ Fin (r + 1)) =>
          (Matrix.of fun k l : Fin (r + 1) ⊕ Fin (r + 1) => ∑ i, ∑ j, Sum.elim G.f G.f' k i * G.Hm i j *
            sig (Sum.elim G.f G.f' l j))⁻¹ kl.1 kl.2)))
    (Sum.elim G.f G.f') G.Hm (sig : E →+* E) Λ hΛ
  let a : ∀ p, (A.loc p).Fp := fun p =>
    if ((G.c p : (A.loc p).Fp) ∈ 𝒪[(A.loc p).Fp]) then 1 else (G.c p : (A.loc p).Fp)⁻¹
  have ha : ∀ p, a p ∈ 𝒪[(A.loc p).Fp] ∧ a p * G.c p ∈ 𝒪[(A.loc p).Fp] ∧ a p ≠ 0 := by
    intro p
    by_cases hc : ((G.c p : (A.loc p).Fp) ∈ 𝒪[(A.loc p).Fp])
    · simp only [a, if_pos hc, one_mul]
      exact ⟨one_mem _, hc, one_ne_zero⟩
    · simp only [a, if_neg hc]
      exact ⟨inv_mem hc, by rw [inv_mul_cancel₀ (Units.ne_zero _)]; exact one_mem _,
        inv_ne_zero (Units.ne_zero _)⟩
  refine ⟨fun p => (D : (A.loc p).Fp) ^ 5 * a p ^ r, fun p => ?_, ?_, ?_⟩
  · have : (D : (A.loc p).Fp) ≠ 0 := by
      haveI := (A.loc p).char0
      exact_mod_cast hD0
    exact mul_ne_zero (pow_ne_zero _ this) (pow_ne_zero _ (ha p).2.2)
  · refine ((GlobalTheory.T.intCast_isUnit_completion_almost_all_places A D hD0).union G.c_unit).subset fun p hp => ?_
    by_contra hq
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hq
    obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := hq
    apply hp
    have hcO : ((G.c p : (A.loc p).Fp) ∈ 𝒪[(A.loc p).Fp]) := hv ▸ (v : 𝒪[(A.loc p).Fp]).2
    refine ⟨u ^ 5, ?_⟩
    simp only [a, if_pos hcO, one_pow, mul_one]
    rw [← hu]
    push_cast
    rfl
  · intro p c0 h M hc0 hc0O hh hM hcl
    haveI := (A.loc p).lf
    haveI := (A.loc p).char0
    obtain ⟨haO, hacO, ha0⟩ := ha p
    have hform := (GlobalTheory.HL.RatExt.rational_extend A (k + 2 * r + 1) p).2.2.2.2.1
    have hZloc : ∀ i j : Fin (r + 1), hf (A.L p) (G.S p).Hm (A.bc p (G.f' j)) (A.bc p (G.f i)) =
        (A.loc p).ιE (G.Zh i j) := by
      intro i j
      rw [G.Hm_eq p, hform]
      rfl
    have hint : ∀ x : E, (∃ o : 𝓞 E, (D : E) * x = o) → (A.loc p).ιE ((D : E) * x) ∈ (A.L p).O := by
      rintro x ⟨o, ho⟩
      exact ((GlobalTheory.HL.PlacesInt.integers_local A).1 _).2 ⟨o, ho.symm⟩ p
    have hDE : algebraMap (A.loc p).Fp (A.loc p).Ep (D : (A.loc p).Fp) = (A.loc p).ιE (D : E) := by
      rw [map_intCast, map_intCast]
    have hDO : (D : (A.loc p).Fp) ∈ 𝒪[(A.loc p).Fp] := intCast_mem _ D
    have hD0' : (D : (A.loc p).Fp) ≠ 0 := by exact_mod_cast hD0
    have hZm : (Matrix.of fun i j : Fin (r + 1) => hf (A.L p) (G.S p).Hm (A.bc p (G.f' j)) (A.bc p (G.f i))) =
        G.Zh.map (A.loc p).ιE := by
      ext i j
      rw [Matrix.of_apply, hZloc]
      rfl
    obtain ⟨hK0, M', hM', hcl'⟩ := loc_close (A.L p) r k (G.S p) (G.c p) (a p)
      (c0 * (D : (A.loc p).Fp) ^ 3) (D : (A.loc p).Fp) ((G.Zh⁻¹).map (A.loc p).ιE) h M (Units.ne_zero _) haO hacO
      (mul_mem hc0O (pow_mem hDO _)) hDO hD0'
      (by
        simp only [G.f_eq p, G.f'_eq p]
        rw [hZm, ← Matrix.map_mul, hZinv, Matrix.map_one _ (map_zero _) (map_one _)])
      (by
        intro i j
        simp only [G.f_eq p, G.f'_eq p]
        rw [hZloc, hDE, ← map_mul]
        exact hint _ (hDv (Sum.inl (i, j))))
      (by
        intro i j
        rw [Matrix.map_apply, hDE, ← map_mul]
        exact hint _ (hDv (Sum.inr (Sum.inl (i, j)))))
      hh (by simpa only [G.f_eq p] using hM)
      (by
        intro i j
        obtain ⟨o, ho, hoe⟩ := hcl i j
        refine ⟨o, ho, ?_⟩
        rw [hoe]
        congr 2
        ring)
    refine ⟨hK0, ?_⟩
    refine GlobalTheory.T.close_on_completed_lattice_of_close_on_frames A r k G Λ D p h M M' c0 hΓinv (fun k l => hDv (Sum.inr (Sum.inr (k, l))))
      (fun x hx l => hDpair x hx l) hDg hh hM (by simpa only [G.f'_eq p] using hM') ?_ ?_
    · intro i j
      obtain ⟨o, ho, hoe⟩ := hcl i j
      refine ⟨algebraMap _ _ ((D : (A.loc p).Fp) ^ 2 * a p ^ r) * o,
        (A.L p).O.mul_mem (algebraMap_mem (A.L p) (mul_mem (pow_mem hDO _) (pow_mem haO _))) ho, ?_⟩
      rw [hoe]
      simp only [map_mul, map_pow]
      ring
    · intro i j
      obtain ⟨o, ho, hoe⟩ := hcl' i j
      refine ⟨algebraMap _ _ (a p ^ r) * o, (A.L p).O.mul_mem (algebraMap_mem (A.L p) (pow_mem haO _)) ho, ?_⟩
      rw [hoe]
      simp only [map_mul, map_pow]
      ring
end GlobalTheory.HL.FrameClose
