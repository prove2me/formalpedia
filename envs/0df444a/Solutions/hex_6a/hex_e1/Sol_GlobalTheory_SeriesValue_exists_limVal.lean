-- Prove2me | solution 1 for GlobalTheory.SeriesValue.exists_limVal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T15:58:49.426157+00:00
-- url     : https://prove2.me/submissions/84557be9-38ed-40b5-a3fb-117268226ead

import Mathlib
import Definitions.hex_d8.hex_59.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsAlgHomValuationSubring
import Definitions.hex_03.hex_28.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsLieCoordinates
import Definitions.hex_c1.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsToJetEq
import Definitions.hex_eb.hex_25.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsUniqueJet
import Theorems.hex_35.hex_a1.Thm_GlobalTheory_SeriesValue_HasVal_unique
import Theorems.hex_45.hex_29.Thm_GlobalTheory_SeriesValue_exists_hasVal
import Theorems.hex_d1.hex_f9.Thm_GlobalTheory_SeriesValue_exists_lim
import Theorems.hex_bc.hex_73.Thm_GlobalTheory_SeriesValue_LimVal_unique

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.SeriesValue
open ReciprocityTheory.ChartRestriction.G.Chart GlobalTheory.JetSer GlobalTheory.ChartBaseChange GlobalTheory.TorsionCharacter ReciprocityTheory.ChartRestriction.G.TB.WickVanishing
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt ev addOf)
variable {V : Type} [CommRing V] {G : Over (Spec (CommRingCat.of V))} [GrpObj G] {d : ℕ}
variable {O : Type} [CommRing O] [Algebra V O]
variable {x : Fam G (Fin d)} {u : PS O 1 d} {A : Type} [CommRing A] [Algebra O A]
variable {p : O}
namespace GlobalTheory.SeriesValue
theorem _root_.solution [IsLocalRing V] (hx : IsUnivChart G d x) (u : PS O 1 d) (p : O)
    [IsPrecomplete (Ideal.span {algebraMap O A p}) A] (I : Ideal A) {m : ℕ}
    (hI : I ^ m ≤ Ideal.span {algebraMap O A p}) (g : specV (algebraMap V O) A ⟶ G)
    (hg : Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ g.left =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ (1 : specV (algebraMap V O) A ⟶ G).left) :
    ∃ k, LimVal x u p g.left k := by
  let P : Ideal A := Ideal.span {algebraMap O A p}
  have ex : ∀ e : ℕ, ∃ k, HasVal x u (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mkₐ O (P ^ (e + 1))).toRingHom) ≫
      g.left) k := fun e => by
    let θ := Ideal.Quotient.mkₐ O (P ^ (e + 1))
    refine exists_hasVal hx u (I.map θ) ⟨m * (e + 1), eq_bot_iff.2 ?_⟩ (res V θ ≫ g) ?_
    · rw [← Ideal.map_pow, Ideal.map_le_iff_le_comap, pow_mul]
      exact (Ideal.pow_right_mono hI _).trans fun a ha => Ideal.Quotient.eq_zero_iff_mem.2 ha
    · have e1 : Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I.map θ))) ≫ (res V θ).left =
          Spec.map (CommRingCat.ofHom (Ideal.quotientMap (I.map θ) θ.toRingHom Ideal.le_comap_map)) ≫
            Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) := by
        show Spec.map _ ≫ Spec.map _ = _
        rw [← Spec.map_comp, ← Spec.map_comp]
        rfl
      rw [← MonObj.comp_one (res V θ), Over.comp_left, Over.comp_left, ← Category.assoc, ← Category.assoc, e1,
        Category.assoc, Category.assoc, hg]
  choose k hk using ex
  obtain ⟨k₀, hk₀⟩ := exists_lim P k fun e => by
    have := (hk (e + 1)).map (Ideal.Quotient.factorₐ O (Ideal.pow_le_pow_right (Nat.le_succ (e + 1))))
    rw [← Category.assoc, ← Spec.map_comp] at this
    exact this.unique hx (hk e)
  refine ⟨k₀, fun R _ _ θ ⟨n, hn⟩ => ?_⟩
  let θ' : (A ⧸ P ^ (n + 1)) →ₐ[O] R := Ideal.Quotient.liftₐ _ θ fun a ha => by
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at ha
    obtain ⟨b, rfl⟩ := ha
    rw [map_mul, map_pow, θ.commutes, pow_succ, hn, zero_mul, mul_zero]
  have := (hk n).map θ'
  rw [← Category.assoc, ← Spec.map_comp, ← hk₀] at this
  exact this
end GlobalTheory.SeriesValue
