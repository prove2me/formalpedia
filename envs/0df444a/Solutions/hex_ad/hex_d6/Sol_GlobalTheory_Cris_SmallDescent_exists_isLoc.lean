-- Prove2me | solution 1 for GlobalTheory.Cris.SmallDescent.exists_isLoc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T00:41:16.374549+00:00
-- url     : https://prove2.me/submissions/912c310e-535a-44d2-a75e-63c2454dc25b

import Mathlib
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_53.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDPMorphismOfComp
import Definitions.hex_a2.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallDescentH1Surjective
import Theorems.hex_ad.hex_b1.Thm_GlobalTheory_CatCoh_H1_mk_surjective
import Theorems.hex_4f.hex_f3.Thm_GlobalTheory_CatCoh_H2_mk_surjective
import Theorems.hex_84.hex_07.Thm_GlobalTheory_DPLoc_exists_away
import Theorems.hex_90.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp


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
open CategoryTheory AlgebraicGeometry DividedPowers ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
  GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham
open GlobalTheory GlobalTheory.Cris GlobalTheory.Cris.SmallDescent
variable {R : Type} [CommRing R] {I : Ideal R} {κ : DividedPowers I} {X : Scheme.{0}}
  {s : X ⟶ Sp R}
namespace GlobalTheory.Cris.SmallDescent
theorem _root_.solution (T : Thick κ s) (x : T.B) : ∃ (L : Thick κ s) (ι : T ⟶ L), IsLoc ι x := by
  obtain ⟨δ', hn, hd, hu⟩ := GlobalTheory.DPLoc.exists_away T.B T.J T.δ x T.nil
  let A := Localization.Away x
  let j : T.B →+* A := algebraMap T.B A
  let J' : Ideal A := T.J.map j
  have hk : RingHom.ker T.π ≤ RingHom.ker ((Ideal.Quotient.mk J').comp j) := fun b hb ↦
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem _ ((T.ker b).1 hb))
  let j₀ : T.B₀ →+* A ⧸ J' := RingHom.liftOfSurjective T.π T.surj ⟨_, hk⟩
  have hj₀ : ∀ b, j₀ (T.π b) = Ideal.Quotient.mk J' (j b) := fun b ↦
    RingHom.liftOfSurjective_comp_apply T.π T.surj ⟨_, hk⟩ b
  let L : Thick κ s :=
    { B := A
      J := J'
      δ := δ'
      nil := hn
      dp := by rw [IsScalarTower.algebraMap_eq R T.B A]; exact IsDPMorphism.comp _ hd T.dp
      B₀ := A ⧸ J'
      π := Ideal.Quotient.mk J'
      surj := Ideal.Quotient.mk_surjective
      ker := fun _ ↦ Ideal.Quotient.eq_zero_iff_mem
      x := spMap j₀ ≫ T.x
      w := by
        rw [Category.assoc, T.w, ← Cris.spMap_comp]
        congr 1
        exact RingHom.ext fun r ↦ (hj₀ _).trans
          (congrArg (Ideal.Quotient.mk J') (IsScalarTower.algebraMap_apply R T.B A r).symm) }
  let ι : T ⟶ L :=
    { φ := IsScalarTower.toAlgHom R T.B A
      φ₀ := j₀
      comm := hj₀
      dp := hd
      pt := rfl }
  refine ⟨L, ι, IsLocalization.Away.algebraMap_isUnit (S := A) x, fun c ↦ ?_, fun n hn ↦ ?_,
    fun S a ha ↦ ?_⟩
  · obtain ⟨N, n, h⟩ := IsLocalization.Away.surj (S := A) x c
    exact ⟨n, N, h⟩
  · obtain ⟨⟨_, M, rfl⟩, h⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers x) A n).1 hn
    exact ⟨M, h⟩
  · let g : A →+* S.B := IsLocalization.Away.lift (g := (a.φ : T.B →+* S.B)) x ha
    have hg : ∀ b, g (j b) = a.φ b := fun b ↦ IsLocalization.Away.lift_eq x ha b
    have hg' : g.comp j = (a.φ : T.B →+* S.B) := RingHom.ext hg
    have hdp : IsDPMorphism δ' S.δ g := hu _ _ _ g (by rw [hg']; exact a.dp)
    have hz : ∀ c ∈ J', (S.π.comp g) c = 0 := fun c hc ↦
      (S.ker _).2 (hdp.1 (Ideal.mem_map_of_mem _ hc))
    let ψ : L ⟶ S :=
      { φ := { g with
          commutes' := fun r ↦ (congrArg g (IsScalarTower.algebraMap_apply R T.B A r)).trans
            ((hg _).trans (a.φ.commutes r)) }
        φ₀ := Ideal.Quotient.lift J' (S.π.comp g) hz
        comm := fun _ ↦ rfl
        dp := hdp
        pt := by
          change spMap _ ≫ spMap j₀ ≫ T.x = S.x
          rw [← Category.assoc, ← Cris.spMap_comp, ← a.pt]
          congr 2
          refine RingHom.ext fun b ↦ ?_
          obtain ⟨b, rfl⟩ := T.surj b
          rw [RingHom.comp_apply, hj₀, a.comm, ← hg]
          rfl }
    exact ⟨ψ, Thick.hom_ext hg⟩
end GlobalTheory.Cris.SmallDescent
