-- Prove2me | solution 1 for GlobalTheory.HeckeDual.card_dual_ker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T07:08:14.911965+00:00
-- url     : https://prove2.me/submissions/73170716-bb7a-458d-ad1b-a16c8b61091f

import Mathlib
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_bd.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_KerScheme
import Definitions.hex_7d.hex_63.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_HeckeKerZero
import Definitions.hex_08.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsGenMovePow
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_1f.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CardEqMapMulKer
import Theorems.hex_c7.hex_a6.Thm_GlobalTheory_HeckeDual_card_eq_map_mul_ker
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory.HkFam
noncomputable section
open GlobalTheory GlobalTheory.HeckeDual
open GlobalTheory.HeckeKerModel
namespace GlobalTheory.HeckeDual
theorem _root_.solution {Q Q' : Type} [CommGroup Q] [CommGroup Q'] (f : Q →* Q') (g : Q' →* Q) (p N : ℕ)
    (hf : Function.Surjective f) (hg : ∀ x, g (f x) = x ^ p ^ 2) (hN : N ≠ 0)
    (h1 : Nat.card (powMonoidHom p : Q →* Q).ker = N) (h2 : Nat.card (powMonoidHom (p ^ 2) : Q →* Q).ker = N ^ 2)
    (h3 : Nat.card f.ker = N) (hdiv : ∀ x : Q, x ^ p = 1 → ∃ y, y ^ p = x) :
    Nat.card g.ker = N ∧ Nat.card (g.ker ⊓ (powMonoidHom p : Q' →* Q').ker : Subgroup Q') =
      Nat.card (f.ker ⊓ (powMonoidHom p : Q →* Q).ker : Subgroup Q) := by
  have hle : ∀ x, f x = 1 → x ^ p ^ 2 = 1 := fun x hx => by rw [← hg, hx, map_one]
  constructor
  · have e := card_eq_map_mul_ker f (powMonoidHom (p ^ 2) : Q →* Q).ker hle
    have e' : (powMonoidHom (p ^ 2) : Q →* Q).ker.map f = g.ker := by
      ext y
      obtain ⟨x, rfl⟩ := hf y
      refine ⟨?_, fun h => ⟨x, (hg x).symm.trans h, rfl⟩⟩
      rintro ⟨z, hz, ez⟩
      rw [← ez]
      exact (hg z).trans hz
    rw [e', h2, h3, sq] at e
    exact (Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hN) e).symm
  · let X : Subgroup Q := (f.ker ⊓ (powMonoidHom p : Q →* Q).ker).comap (powMonoidHom p)
    have hX : ∀ x, x ∈ X ↔ f x ^ p = 1 ∧ x ^ p ^ 2 = 1 := fun x => by
      rw [← map_pow, sq, pow_mul]
      rfl
    have e := card_eq_map_mul_ker f X fun x hx => (hX x).2 ⟨by rw [show f x = 1 from hx, one_pow], hle x hx⟩
    have e₂ := card_eq_map_mul_ker (powMonoidHom p) X fun x hx => (hX x).2 (by
      have hx' : x ^ p = 1 := hx
      rw [← map_pow, sq, pow_mul, hx', map_one, one_pow]
      exact ⟨rfl, rfl⟩)
    have e' : X.map f = g.ker ⊓ (powMonoidHom p : Q' →* Q').ker := by
      ext y
      obtain ⟨x, rfl⟩ := hf y
      refine ⟨?_, fun h => ⟨x, (hX x).2 ⟨h.2, (hg x).symm.trans h.1⟩, rfl⟩⟩
      rintro ⟨z, hz, ez⟩
      rw [← ez]
      exact ⟨(hg z).trans ((hX z).1 hz).2, ((hX z).1 hz).1⟩
    have e₂' : X.map (powMonoidHom p) = f.ker ⊓ (powMonoidHom p : Q →* Q).ker := by
      refine Subgroup.map_comap_eq_self fun x hx => hdiv x hx.2
    rw [e', h3] at e
    rw [e₂', h1] at e₂
    exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hN) (e.symm.trans e₂)
end GlobalTheory.HeckeDual
