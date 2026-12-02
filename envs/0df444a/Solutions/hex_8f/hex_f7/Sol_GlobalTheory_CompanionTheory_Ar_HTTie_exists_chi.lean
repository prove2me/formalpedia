-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HTTie.exists_chi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T18:28:31.611154+00:00
-- url     : https://prove2.me/submissions/099d3411-ac34-4841-a368-6f9aba6e80f7

import Mathlib
import Definitions.hex_03.hex_1c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHTFormOver
import Definitions.hex_a5.hex_7b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GenWeil
import Definitions.hex_7c.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenPtSpecializes
import Definitions.hex_2b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModel
import Definitions.hex_0c.hex_59.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SectionEqZeroOfValuesStatement
import Definitions.hex_e5.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsCharacterSectionStatement
import Definitions.hex_e0.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueTangentDualNumberStatement
import Definitions.hex_d6.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsStalkFractionOfGenericStatement
import Definitions.hex_75.hex_68.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorusPointOverFractionFieldStatement
import Definitions.hex_15.hex_66.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionLiftIsClosedImmersionStatement
import Definitions.hex_df.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SectionExtendsFromStalkPullbackStatement
import Definitions.hex_39.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_NatCastSmulMemHtLat
import Theorems.hex_c6.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_HTTie_tors_ex
import Theorems.hex_62.hex_ac.Thm_GlobalTheory_CompanionTheory_Ar_HTTie_tors_mul
import Theorems.hex_ce.hex_6c.Thm_GlobalTheory_CompanionTheory_Ar_HTTie_exists_reg
import Theorems.hex_0f.hex_77.Thm_GlobalTheory_finitePartMap_id
import Theorems.hex_a9.hex_03.Thm_GroundTheory_PAdicHodge_FiniteFlatGroupScheme_Hom_mapPoints_apply
import Theorems.hex_cb.hex_bd.Thm_GroundTheory_PAdicHodge_FiniteFlatGroupScheme_Hom_mapPoints_id
import Theorems.hex_01.hex_30.Thm_GroundTheory_PAdicHodge_FiniteFlatGroupScheme_pointsFunctor_obj
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_2e.hex_6b.Thm_P2M_GlobalTheory_finitePartOver__left_d5a1e4157cb7
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.finitePartMap_id
attribute [local simp] GroundTheory.PAdicHodge.FiniteFlatGroupScheme.Hom.mapPoints_apply
attribute [local simp] GroundTheory.PAdicHodge.FiniteFlatGroupScheme.Hom.mapPoints_id
attribute [local simp] GroundTheory.PAdicHodge.FiniteFlatGroupScheme.pointsFunctor_obj
attribute [local simp] P2M_GlobalTheory_finitePartOver__left_d5a1e4157cb7



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HTTie
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X} {G : Over X} [GrpObj G]
  {R : Type} [CommRing R] [IsDomain R] {T : Type} [CommGroup T] {Γ' : QFGroup R T}
  {x : Spec (CommRingCat.of R) ⟶ X} {N : ℕ} {i : Γ'.G.left ⟶ G.left} (k : FractionRing R →+* Ω)
variable {L : LB G.left} {e : (Over.mk ξ ⟶ G) → (Over.mk ξ ⟶ G) → Ωˣ}
namespace GlobalTheory.CompanionTheory.Ar.HTTie
theorem _root_.solution [IsCommMonObj G] [IsIntegrallyClosed R] (hw : GenWeil G L ξ N e) (hN : N ≠ 0)
    (h : Γ'.IsTorsionAlong G x N i)
    (hk : Spec.map (CommRingCat.ofHom (k.comp (algebraMap R (FractionRing R)))) ≫ x = ξ)
    (hfrac : ∀ a : Ω, ∃ b c : R, k (algebraMap R _ c) ≠ 0 ∧ a * k (algebraMap R _ c) = k (algebraMap R _ b))
    {y : Over.mk ξ ⟶ G} (hy : y ^ N = 1) :
    ∃ χ : T →* Rˣ, ∀ t (g : Over.mk ξ ⟶ G), g.left = ptG k i t → (e y g : Ω) = k (algebraMap R _ (χ t : R)) := by
  classical
  have hinj : Function.Injective (k.comp (algebraMap R (FractionRing R))) :=
    k.injective.comp (IsFractionRing.injective R (FractionRing R))
  choose g hgN hgl using tors_ex (Γ' := Γ') (N := N) (i := i) k h hk
  have hone : ∀ t s, (g t * g s) = g (t * s) := fun t s =>
    Over.OverMorphism.ext ((tors_mul k h hk (hgl t) (hgl s)).trans (hgl _).symm)
  let u : T →* Ωˣ := MonoidHom.mk' (fun t => e y (g t)) (fun t s => by
    rw [← hone, hw.mul_right y _ _ hy (hgN t) (hgN s)])
  choose c hc using fun t => exists_reg k hw hN hfrac hy (hgN t)
  let m : T →* R :=
    { toFun := c
      map_one' := hinj (by
        have := hc 1
        have h1 : (u 1 : Ω) = 1 := by rw [map_one]; rfl
        simpa [u] using this.trans h1)
      map_mul' := fun t s => hinj (by
        have h1 : (u (t * s) : Ω) = u t * u s := by rw [map_mul]; rfl
        have h2 := hc (t * s)
        simp only [RingHom.comp_apply, map_mul]
        rw [h2, hc t, hc s]
        exact h1) }
  refine ⟨m.toHomUnits, fun t g' hg' => ?_⟩
  have : g' = g t := Over.OverMorphism.ext (hg'.trans (hgl t).symm)
  rw [this, MonoidHom.coe_toHomUnits]
  exact (hc t).symm
end GlobalTheory.CompanionTheory.Ar.HTTie
