-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.Tor.isoInv_isGen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:33:47.485129+00:00
-- url     : https://prove2.me/submissions/d77824cd-f2b5-4c64-8346-35ea97f2a77e

import Definitions.hex_6e.hex_2c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_OverExtOfPoints
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_b6.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PullGenLBIsGen
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Semi
private theorem res_res_lemma {X : Scheme.{0}} {U V W : X.Opens} (h1 : V ≤ U) (h2 : W ≤ V)
    (x : Γ(X, U)ˣ) : res h2 (res h1 x) = res (h2.trans h1) x := by
  ext
  change (X.presheaf.map (homOfLE h1).op ≫ X.presheaf.map (homOfLE h2).op).hom (x : Γ(X, U)) = _
  rw [← Functor.map_comp]
  rfl
private theorem inv_of_eq_mul_inv_mul {G : Type*} [CommGroup G] {a b l m : G} (e : a = m * l⁻¹ * b) :
    a⁻¹ = l * m⁻¹ * b⁻¹ := by
  subst e
  rw [mul_inv_rev, mul_inv_rev, inv_inv, mul_comm]
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
end
end

set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Semi
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
theorem _root_.solution {X : Scheme.{0}} {L M : LB X} {t : LB.Iso L M} (ht : t.IsGen) : (isoInv t).IsGen := by
  unfold LB.Gen.IsGen at ht ⊢
  rintro (p : L.ι × M.ι) (q : L.ι × M.ι)
  have key : ∀ (a : Γ(X, M.U p.2 ⊓ L.U p.1)ˣ) (b : Γ(X, M.U q.2 ⊓ L.U q.1)ˣ),
      res (inf_le_left : M.U p.2 ⊓ L.U p.1 ⊓ (M.U q.2 ⊓ L.U q.1) ≤ M.U p.2 ⊓ L.U p.1) a =
        res (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left) :
            M.U p.2 ⊓ L.U p.1 ⊓ (M.U q.2 ⊓ L.U q.1) ≤ M.U p.2 ⊓ M.U q.2) (M.g p.2 q.2) *
          (res (le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right) :
            M.U p.2 ⊓ L.U p.1 ⊓ (M.U q.2 ⊓ L.U q.1) ≤ L.U p.1 ⊓ L.U q.1) (L.g p.1 q.1))⁻¹ *
        res (inf_le_right : M.U p.2 ⊓ L.U p.1 ⊓ (M.U q.2 ⊓ L.U q.1) ≤ M.U q.2 ⊓ L.U q.1) b →
      res (inf_le_left : L.U p.1 ⊓ M.U p.2 ⊓ (L.U q.1 ⊓ M.U q.2) ≤ L.U p.1 ⊓ M.U p.2)
          (res (inf_comm (L.U p.1) (M.U p.2)).le a)⁻¹ =
        res (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left) :
            L.U p.1 ⊓ M.U p.2 ⊓ (L.U q.1 ⊓ M.U q.2) ≤ L.U p.1 ⊓ L.U q.1) (L.g p.1 q.1) *
          (res (le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right) :
            L.U p.1 ⊓ M.U p.2 ⊓ (L.U q.1 ⊓ M.U q.2) ≤ M.U p.2 ⊓ M.U q.2) (M.g p.2 q.2))⁻¹ *
        res (inf_le_right : L.U p.1 ⊓ M.U p.2 ⊓ (L.U q.1 ⊓ M.U q.2) ≤ L.U q.1 ⊓ M.U q.2)
          (res (inf_comm (L.U q.1) (M.U q.2)).le b)⁻¹ := by
    intro a b e
    have hW : L.U p.1 ⊓ M.U p.2 ⊓ (L.U q.1 ⊓ M.U q.2) ≤ M.U p.2 ⊓ L.U p.1 ⊓ (M.U q.2 ⊓ L.U q.1) :=
      fun _ hx => ⟨⟨hx.1.2, hx.1.1⟩, ⟨hx.2.2, hx.2.1⟩⟩
    have e' := congrArg (res hW) e
    simp only [map_mul, map_inv, res_res_lemma] at e' ⊢
    exact inv_of_eq_mul_inv_mul e'
  exact key _ _ (ht (p.2, p.1) (q.2, q.1))
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
