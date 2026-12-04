-- Prove2me | solution 1 for GlobalTheory.MatchCoord.MeetsOpens.exists_lbIso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T09:38:46.366074+00:00
-- url     : https://prove2.me/submissions/d9d2bf3b-92b5-427d-b16a-e9da5701df17

import Mathlib
import Definitions.hex_2d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PolarizedAbelianEmbeddingBySections
import Definitions.hex_40.hex_55.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorsionEqOneOfTranslationKeepsRatios
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_c5.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_UnifPreGenericFibreSurjectiveAppTopAndIsIntegral
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_d1.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_MeetsOpensOfSeparatesSections
import Theorems.hex_f8.hex_f2.Thm_GlobalTheory_MatchCoord_mem_of_le
import Theorems.hex_66.hex_49.Thm_GlobalTheory_MatchCoord_le_of_mem
import Theorems.hex_1f.hex_b8.Thm_GlobalTheory_MatchCoord_valF_mul
import Theorems.hex_11.hex_77.Thm_P2M_GlobalTheory_MatchCoord_valF_one__80929d068a9e
import Theorems.hex_68.hex_c3.Thm_GlobalTheory_MatchCoord_valF_res
import Theorems.hex_b8.hex_a9.Thm_GlobalTheory_MatchCoord_valF_appLE
import Theorems.hex_6b.hex_d0.Thm_GlobalTheory_MatchCoord_MeetsOpens_fn_ext
import Theorems.hex_38.hex_2e.Thm_GlobalTheory_MatchCoord_MeetsOpens_exists_fn
import Theorems.hex_7a.hex_3d.Thm_GlobalTheory_MatchCoord_le_chart
import Theorems.hex_d6.hex_d1.Thm_GlobalTheory_MatchCoord_stk_valF_g
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_35.hex_9f.Thm_GlobalTheory_AmpleSpan_IsRatio_basicOpen
import Theorems.hex_2c.hex_ff.Thm_GlobalTheory_AmpleSpan_isUnit_gs_iff
import Theorems.hex_13.hex_7b.Thm_GlobalTheory_AmpleSpan_mem_nonzeroLocus_iff_gs
import Theorems.hex_47.hex_b3.Thm_GlobalTheory_LBGerm_isUnit_gs_iff
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_b2.hex_a1.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_div_g
import Theorems.hex_19.hex_9f.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_appLE
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_79.hex_76.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_toStk_valF
import Theorems.hex_cb.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
  TopologicalSpace
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.MatchCoord
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AmpleSpan GlobalTheory.ThetaScalar
variable {F : Type} [Field F] {X X' Y : Scheme.{0}} {J : Type*}
variable {x : J → (Sp F ⟶ X)} {x' : J → (Sp F ⟶ X')}
variable {L : LB X} {L' : LB X'}
namespace GlobalTheory.MatchCoord
namespace MeetsOpens
theorem _root_.solution [IsReduced X] (hx : MeetsOpens x) (β : X ⟶ X') (hβ : ∀ j, x j ≫ β = x' j)
    {τ : J → L.ι → F} {τ' : J → L'.ι → F} (hτ : ∀ j, IsFrameAt L (x j) (τ j)) (hτ' : ∀ j, IsFrameAt L' (x' j) (τ' j))
    {N M : ℕ} (hM : M = N + 1) {I₁ κ : Type} (s : I₁ → H0 L N) (s' : I₁ → H0 L' N) (t : κ → H0 L M) (t' : κ → H0 L' M)
    (hs : ⨆ i, nonzeroLocus (s i) = ⊤) (hs' : ⨆ i, nonzeroLocus (s' i) = ⊤)
    (ht : ⨆ i, nonzeroLocus (t i) = ⊤) (ht' : ⨆ i, nonzeroLocus (t' i) = ⊤)
    (vs : ∀ i j, ∃ c, HasValueAt (s i) (x j) (τ j) c ∧ HasValueAt (s' i) (x' j) (τ' j) c)
    (vt : ∀ i j, ∃ c, HasValueAt (t i) (x j) (τ j) c ∧ HasValueAt (t' i) (x' j) (τ' j) c) :
    ∃ w : LB.Iso L (L'.pull β), w.IsGen ∧ ∀ j a a', ⊤ ≤ x j ⁻¹ᵁ L.U a → ⊤ ≤ x' j ⁻¹ᵁ L'.U a' →
      valF (x j) _ (w.s (fun _ => a', a)).val * τ j a = τ' j a' := by
  subst hM
  choose c hc hc' using vs
  choose d hd hd' using vt
  let W : L'.ι → L.ι → X.Opens := fun a' a => (L'.pull β).U (fun _ => a') ⊓ L.U a
  have mem : ∀ {j a' a}, ⊤ ≤ x j ⁻¹ᵁ W a' a ↔ ⊤ ≤ x j ⁻¹ᵁ L.U a ∧ ⊤ ≤ x' j ⁻¹ᵁ L'.U a' := fun {j a' a} => by
    rw [← hβ]
    exact ⟨fun h => ⟨le_of_mem (mem_of_le h).2, le_of_mem (mem_pull.1 (mem_of_le h).1)⟩,
      fun h => le_of_mem ⟨mem_pull.2 (mem_of_le h.2), mem_of_le h.1⟩⟩
  have loc : ∀ a' a, ∃ w : Γ(X, W a' a)ˣ, ∀ j, ⊤ ≤ x j ⁻¹ᵁ W a' a → valF (x j) _ w.val = τ' j a' / τ j a := by
    intro a' a
    have l : W a' a ≤ chart L a := inf_le_right.trans le_chart
    have l' : W a' a ≤ β ⁻¹ᵁ chart L' a' := fun _ h => le_chart (mem_pull.1 h.1)
    let A : ∀ {n : ℕ}, H0 L n → Γ(X, W a' a) := fun u => resG X l (u.f fun _ => a)
    let B : ∀ {n : ℕ}, H0 L' n → Γ(X, W a' a) := fun u => (β.appLE _ _ l').hom (u.f fun _ => a')
    have vA : ∀ {n : ℕ} {u : H0 L n} {j e}, HasValueAt u (x j) (τ j) e → ⊤ ≤ x j ⁻¹ᵁ W a' a →
        valF (x j) _ (A u) = e * τ j a ^ n := fun h hj => (valF_res l hj _).trans (h a (mem.1 hj).1)
    have vB : ∀ {n : ℕ} {u : H0 L' n} {j e}, HasValueAt u (x' j) (τ' j) e → ⊤ ≤ x j ⁻¹ᵁ W a' a →
        valF (x j) _ (B u) = e * τ' j a' ^ n := fun h hj =>
      (valF_appLE β _ l' hj _).trans (by rw [hβ]; exact h a' (mem.1 hj).2)
    have cov : ∀ {n n' : ℕ} {I₁ κ : Type} (u : I₁ → H0 L n) (u' : κ → H0 L' n'), ⨆ i, nonzeroLocus (u i) = ⊤ →
        ⨆ i, nonzeroLocus (u' i) = ⊤ → ∀ y ∈ W a' a, ∃ p : I₁ × κ, y ∈ X.basicOpen (A (u p.1) * B (u' p.2)) :=
      fun u u' hu hu' y hy => by
        obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hu.ge (Set.mem_univ y))
        obtain ⟨k, hk⟩ := Opens.mem_iSup.1 (hu'.ge (Set.mem_univ (β y)))
        refine ⟨(i, k), (isUnit_gs_iff (𝟙 X) y _ hy _).1 ?_⟩
        refine (congrArg IsUnit ((gs_mul _ y _ hy _ _).trans (congrArg₂ (· * ·) (gs_res _ y l hy _)
          ((gs_appLE β _ _ l' (𝟙 X) y hy _).trans (congrArg (gs · y _ _) (Category.id_comp β)))))).mpr ?_
        exact ((mem_nonzeroLocus_iff_gs (u i) (𝟙 X) y (k := fun _ => a) (l hy)).1 hi).mul
          ((mem_nonzeroLocus_iff_gs (u' k) β y (k := fun _ => a') (l' hy)).1 hk)
    obtain ⟨w, hw⟩ := hx.exists_fn (W a' a) (fun j => τ' j a' / τ j a) (fun p : κ × I₁ => A (s p.2) * B (t' p.1))
      (fun p => A (t p.1) * B (s' p.2)) (cov t s' ht hs') fun j p hj => by
        have := (hτ j).1 a (mem.1 hj).1
        rw [valF_mul hj, valF_mul hj, vA (hc _ j) hj, vA (hd _ j) hj, vB (hc' _ j) hj, vB (hd' _ j) hj]
        field_simp
        ring
    obtain ⟨w', hw'⟩ := hx.exists_fn (W a' a) (fun j => τ j a / τ' j a') (fun p : I₁ × κ => A (t p.2) * B (s' p.1))
      (fun p => A (s p.1) * B (t' p.2)) (cov s t' hs ht') fun j p hj => by
        have := (hτ' j).1 a' (mem.1 hj).2
        rw [valF_mul hj, valF_mul hj, vA (hc _ j) hj, vA (hd _ j) hj, vB (hc' _ j) hj, vB (hd' _ j) hj]
        field_simp
        ring
    have e : w * w' = 1 := hx.fn_ext fun j hj => by
      have := (hτ j).1 a (mem.1 hj).1
      have := (hτ' j).1 a' (mem.1 hj).2
      rw [valF_mul hj, hw j hj, hw' j hj, valF_one' hj]
      field_simp
    exact ⟨⟨w, w', e, (mul_comm _ _).trans e⟩, hw⟩
  choose w hw using loc
  refine ⟨⟨fun p => w (p.1 PUnit.unit) p.2⟩, ?_, fun j a a' ha ha' => ?_⟩
  · rintro ⟨I, a⟩ ⟨I', b⟩
    obtain ⟨a', rfl⟩ : ∃ a', I = fun _ => a' := ⟨I PUnit.unit, rfl⟩
    obtain ⟨b', rfl⟩ : ∃ b', I' = fun _ => b' := ⟨I' PUnit.unit, rfl⟩
    refine Units.ext (hx.fn_ext (U := W a' a ⊓ W b' b) fun j hj => ?_)
    have h₁ : ⊤ ≤ x j ⁻¹ᵁ W a' a := le_of_mem (mem_of_le hj).1
    have h₂ : ⊤ ≤ x j ⁻¹ᵁ W b' b := le_of_mem (mem_of_le hj).2
    have g : valF (x j) (W a' a ⊓ W b' b) ((LB.div (L'.pull β) L).g (fun _ => a', a) (fun _ => b', b)).val *
        valF (x j) (L.U a ⊓ L.U b) (L.g a b).val = valF (x' j) (L'.U a' ⊓ L'.U b') (L'.g a' b').val := by
      refine (toStk (pt F)).injective ?_
      rw [map_mul, stk_valF_g (mem.1 h₁).1 (mem.1 h₂).1,
        stk_valF_g (mem.1 h₁).2 (mem.1 h₂).2, ← hβ]
      refine (congrArg (· * _) (toStk_valF (x j) (W a' a ⊓ W b' b) _ (mem_of_le hj) _)).trans ?_
      exact congrArg Units.val (eq_mul_inv_iff_mul_eq.1 (gm_div_g (x j) (pt F) a' b' a b
        (mem_pull.1 (mem_of_le h₁).1) (mem_pull.1 (mem_of_le h₂).1) (mem_of_le h₁).2 (mem_of_le h₂).2))
    refine ((valF_res inf_le_left hj _).trans (hw a' a j h₁)).trans (Eq.trans ?_ ((valF_mul hj _ _).trans
      (congrArg (_ * ·) ((valF_res inf_le_right hj _).trans (hw b' b j h₂)))).symm)
    have n₁ := (hτ j).1 a (mem.1 h₁).1
    have n₂ := (hτ j).1 b (mem.1 h₂).1
    rw [div_eq_iff n₁, (hτ' j).2 a' b' (mem.1 h₁).2 (mem.1 h₂).2, ← g, (hτ j).2 a b (mem.1 h₁).1 (mem.1 h₂).1]
    field_simp
  · exact (congrArg (· * _) (hw a' a j (mem.2 ⟨ha, ha'⟩))).trans (div_mul_cancel₀ _ ((hτ j).1 a ha))
end MeetsOpens
end GlobalTheory.MatchCoord
