-- Prove2me | solution 1 for GlobalTheory.HL.PrimVol.fibre_card
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T15:33:07.940826+00:00
-- url     : https://prove2.me/submissions/9ff9cd66-7036-426a-a40b-e157bb693756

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
import Theorems.hex_c5.hex_d7.Thm_GlobalTheory_HL_PrimVol_form_add_left
import Theorems.hex_ee.hex_8f.Thm_GlobalTheory_HL_PrimVol_form_smul_left
import Theorems.hex_ca.hex_2e.Thm_GlobalTheory_HL_PrimVol_form_sum_left
import Theorems.hex_53.hex_c9.Thm_GlobalTheory_HL_PrimVol_form_sum_right
import Theorems.hex_c5.hex_60.Thm_GlobalTheory_HL_PrimVol_mem_mul_herm
import Theorems.hex_89.hex_ed.Thm_GlobalTheory_HL_PrimVol_mem_mul_tup
import Theorems.hex_6d.hex_0a.Thm_GlobalTheory_HL_PrimVol_smul_mem_lat
import Theorems.hex_2f.hex_77.Thm_GlobalTheory_HL_PrimVol_prim_add
import Theorems.hex_0a.hex_57.Thm_GlobalTheory_HL_PrimVol_gram_herm
import Theorems.hex_20.hex_9f.Thm_GlobalTheory_HL_PrimVol_herm_sub
import Theorems.hex_ad.hex_49.Thm_GlobalTheory_HL_PrimVol_gram_add
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_3e.hex_6e.Thm_GlobalTheory_GramCount_Prim_map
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
theorem _root_.solution {n m : ℕ} {Hm : Matrix (Fin n) (Fin n) E} (h : IsHerm L Hm)
    {Λ : Submodule L.O (Fin n → E)} (hΛ : IsSD L Hm Λ) (hcj : ∀ x ∈ L.O, L.cj x ∈ L.O)
    {p : E} (hp : p ∈ L.O) (hp' : IsUnit p) (hc : L.cj p = p)
    (hu : ∀ c ∈ L.O, ∃ u ∈ L.O, (1 + p * c) * u = 1)
    (b : Fin n → Fin n → E) (hb : ∀ i j, hf L Hm (b i) (b j) = if i = j then 1 else 0)
    (hbΛ : Λ = Submodule.span L.O (Set.range b)) (R : Finset E) (hR : ∀ u ∈ R, u ∈ L.O)
    (hR' : ∀ u ∈ L.O, ∃! w, w ∈ R ∧ ∃ c ∈ L.O, u - w = p * c)
    {G : Matrix (Fin m) (Fin m) E} (hG : IsHerm L G) (S : Set (Fin m → Fin n → E))
    (hS : S = {x : Fin m → Fin n → E | (∀ a i, x a i ∈ R) ∧
      (∃ y : Fin m → Fin n → E, (∀ a i, y a i ∈ L.O) ∧
        ∀ a b, hf L 1 (x a) (y b) = if a = b then 1 else 0) ∧
      ∀ a b, ∃ c ∈ L.O, hf L 1 (x b) (x a) - G a b = p * c})
    (U : Set ((Fin m → Fin n → E) ⧸ (tupLat L Λ m).map (DistribMulAction.toAddMonoidHom _ p)))
    (hU : U = QuotientAddGroup.mk '' {z | IsPrimT L Hm Λ z ∧
      gramT L Hm z - G ∈ (hermLat L m).map (DistribMulAction.toAddMonoidHom _ p)}) :
    U.Finite ∧ U.ncard = S.ncard := by
  have hi : ∀ x ∈ Λ, ∀ y ∈ Λ, hf L Hm x y ∈ L.O := fun x hx y hy => (hΛ.2 _).2 hy _ hx
  have hbm : ∀ i, b i ∈ Λ := fun i => hbΛ ▸ Submodule.subset_span ⟨i, rfl⟩
  let φ : (Fin n → E) → (Fin n → E) := fun x => ∑ i, x i • b i
  have hφb : ∀ x i, hf L Hm (φ x) (b i) = x i := by
    intro x i
    simp [φ, form_sum_left, hb]
  have hφ : ∀ x y, hf L Hm (φ x) (φ y) = hf L 1 x y := by
    intro x y
    rw [show φ y = ∑ i, y i • b i from rfl, form_sum_right]
    simp only [hφb]
    simp [hf, Matrix.one_apply, mul_comm]
  have hφm : ∀ x, (∀ i, x i ∈ L.O) → φ x ∈ Λ := fun x hx =>
    Λ.sum_mem fun i _ => smul_mem_lat L (hx i) (hbm i)
  have hφs : ∀ v ∈ Λ, ∃ x, (∀ i, x i ∈ L.O) ∧ φ x = v := by
    intro v hv
    rw [hbΛ, Submodule.mem_span_range_iff_exists_fun] at hv
    obtain ⟨c, rfl⟩ := hv
    exact ⟨fun i => c i, fun i => (c i).2, rfl⟩
  have hφa : ∀ x y, φ (x + p • y) = φ x + p • φ y := by
    intro x y
    simp [φ, add_smul, Finset.sum_add_distrib, Finset.smul_sum, mul_smul]
  have hSf : S.Finite := by
    refine (Set.Finite.pi' (fun _ : Fin m => Set.Finite.pi' (fun _ : Fin n => R.finite_toSet))).subset ?_
    intro x hx
    rw [hS] at hx
    exact hx.1
  have hUS : U = (fun x => QuotientAddGroup.mk (fun a => φ (x a))) '' S := by
    rw [hU, hS]
    ext q
    constructor
    · rintro ⟨z, ⟨hz, hzG⟩, rfl⟩
      choose x0 hx0 hx0z using fun a => hφs (z a) (hz.1 a)
      choose x hxR c hcO hxc using fun a i => (hR' (x0 a i) (hx0 a i)).exists
      have hxz : (fun a => φ (x a)) = z + p • fun a => φ (-c a) := by
        funext a
        simp only [Pi.add_apply, Pi.smul_apply]
        rw [← hx0z a, ← hφa]
        congr 1
        funext i
        simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
        linear_combination -hxc a i
      have hw : ∀ a, φ (-c a) ∈ Λ := fun a => hφm _ fun i => L.O.neg_mem (hcO a i)
      obtain ⟨-, y, hy, hxy⟩ := hxz ▸ prim_add L hΛ hcj hp hu hz hw
      have hg := AddSubgroup.add_mem _ (gram_add L h hΛ hp hp' hc hz.1 hw) hzG
      rw [sub_add_sub_cancel, ← hxz] at hg
      choose y0 hy0 hy0y using fun a => hφs (y a) (hy a)
      refine ⟨x, ⟨hxR, ⟨y0, hy0, fun a a' => ?_⟩, fun a a' => ?_⟩, ?_⟩
      · rw [← hφ, hy0y]; exact hxy a a'
      · rw [← hφ]; exact ((mem_mul_herm L hp' hc _).1 hg).2 a a'
      · refine QuotientAddGroup.eq_iff_sub_mem.2 ((mem_mul_tup L Λ p _).2 ⟨_, hw, ?_⟩)
        rw [hxz, add_sub_cancel_left]
    · rintro ⟨x, ⟨hxR, ⟨y, hy, hxy⟩, hxG⟩, rfl⟩
      refine ⟨_, ⟨⟨fun a => hφm _ fun i => hR _ (hxR a i), fun a => φ (y a), fun a => hφm _ (hy a),
        fun a a' => ?_⟩, (mem_mul_herm L hp' hc _).2 ⟨herm_sub L (gram_herm L h _) hG,
        fun a a' => ?_⟩⟩, rfl⟩
      · rw [hφ]; exact hxy a a'
      · have := hxG a a'
        rw [← hφ] at this
        exact this
  rw [hUS]
  refine ⟨hSf.image _, Set.InjOn.ncard_image ?_⟩
  intro x hx x' hx' hxx
  rw [hS] at hx hx'
  obtain ⟨w, hw, hw'⟩ := (mem_mul_tup L Λ p _).1 (QuotientAddGroup.eq_iff_sub_mem.1 hxx)
  funext a i
  have h1 : φ (x a) = φ (x' a) + p • w a := by
    have := congrFun hw' a
    simp only [Pi.sub_apply, Pi.smul_apply] at this
    rw [← this]; abel
  have h2 : x a i - x' a i = p * hf L Hm (w a) (b i) := by
    rw [← hφb (x a) i, h1, form_add_left, form_smul_left, hφb]; ring
  exact (hR' (x a i) (hR _ (hx.1 a i))).unique ⟨hx.1 a i, 0, L.O.zero_mem, by simp⟩
    ⟨hx'.1 a i, _, hi _ (hw a) _ (hbm i), h2⟩
end GlobalTheory.HL.PrimVol
