-- Prove2me | solution 1 for GlobalTheory.Relabel.actV_compat_of_torsion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T03:57:02.532121+00:00
-- url     : https://prove2.me/submissions/2481c501-1fb9-4180-8798-96a710a14cd4

import Mathlib
import Definitions.hex_1b.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_WithISelf
import Definitions.hex_bf.hex_32.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_DenseTorsionAndEqOne
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ValuesIsoRespectsEndomorphismOfTorsionCompat
import Theorems.hex_c9.hex_80.Thm_GlobalTheory_Relabel_fibre_ext_of_torsion
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex GlobalTheory.Relabel
open GlobalTheory GlobalTheory.Relabel
namespace GlobalTheory.Relabel
theorem _root_.solution : Laws → ∀ (R : Type) [CommRing R] [IsDomain R] (D D' : DegPre R) (F : Type) [Field F] [IsAlgClosed F] [Algebra (FractionRing R) F] (N N' : NumD F) (ν : NumOf D F N) (ν' : NumOf D' F N') (I : NumB.Iso N.toNumB N'.toNumB), GeoIso ν ν' I → ∀ (O : Type) [CommRing O] [StarRing O] (oa : D.P.OAct O) (oa' : D'.P.OAct O) (n : ℕ), n.Prime → (n : F) ≠ 0 → ∀ x : O, (∀ (j : ℕ) (b : N.A), b ^ n ^ j = 1 → I.φ (actV ν oa x b) = actV ν' oa' x (I.φ b)) → ∀ b, I.φ (actV ν oa x b) = actV ν' oa' x (I.φ b) := by
  intro hL R _ _ D D' F _ _ _ N N' ν ν' I ⟨φ, _, _, _, _, hφ, _⟩ O _ _ oa oa' n hn hF x h b
  have := D'.P.isAb.proper
  have e₁ : ∀ b, lift (𝟙 _) (ν.eA b) ≫ (_ ◁ oa.act x) ≫ φ.hom ≫ snd _ _ = ν'.eA (I.φ (actV ν oa x b)) := fun b => by
    rw [lift_whiskerLeft_assoc, ← ν.eA.apply_symm_apply (ν.eA b ≫ oa.act x), reassoc_of% hφ, lift_snd]
    rfl
  have e₂ : ∀ b, lift (𝟙 _) (ν.eA b) ≫ φ.hom ≫ snd _ _ ≫ oa'.act x = ν'.eA (actV ν' oa' x (I.φ b)) := fun b => by
    rw [reassoc_of% hφ, lift_snd_assoc, actV, MulEquiv.apply_symm_apply]
  refine ν'.eA.injective ?_
  rw [← e₁, ← e₂]
  refine fibre_ext_of_torsion hL D.P _ hn.two_le hF _ _ (fun j c hc => ?_) _
  obtain ⟨c, rfl⟩ := ν.eA.surjective c
  exact (e₁ c).trans ((congrArg ν'.eA (h j c (ν.eA.injective (by rw [map_pow, hc, map_one])))).trans (e₂ c).symm)
end GlobalTheory.Relabel
