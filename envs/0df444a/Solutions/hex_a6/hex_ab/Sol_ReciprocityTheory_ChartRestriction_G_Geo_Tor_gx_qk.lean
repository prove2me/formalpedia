-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.Tor.gx_qk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T00:07:41.264797+00:00
-- url     : https://prove2.me/submissions/0792b6e4-2801-45b3-aa1a-65ddffd6b6e9

import Definitions.hex_8f.hex_98.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_MoveQkCore
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_f5.hex_2a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsGenVal
import Theorems.hex_51.hex_e8.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gx_add
import Theorems.hex_7b.hex_2c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gx_iota
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {F : Type} [Field F] [Algebra (FractionRing R) F]
variable {T : Over (Sp R)} (σ : T ⟶ TF (R := R) F) {y : T.left} {J : (T.left ⟶ D.P.A.left) → D.P.L.ι} (hJ : Good D.P.L y J)
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
theorem _root_.solution {n : ℕ} (q : QkPt D F n) (χ : D.X) : gx σ hJ q.g χ ^ n = ix σ hJ q.y χ := by
  obtain ⟨h, ⟨gs, g₀, st, rfl⟩, hi⟩ := q.eq
  have : ∀ (i : ℕ) (hi : i < n + 1), gx σ hJ (gs ⟨i, hi⟩) χ = gx σ hJ q.g χ ^ i := fun i hi => by
    induction i with
    | zero => exact Ex.ext ((congrArg (σ ≫ ·) g₀.1).trans (MonObj.comp_one σ)) ((val_corr hJ (g₀.2 χ) σ.left).trans (val_one _))
    | succ i ih => exact (gx_add σ hJ (st ⟨i, by omega⟩) χ).trans (by rw [pow_succ, ← ih (by omega)]; rfl)
  exact (this n (Nat.lt_succ_self n)).symm.trans (gx_iota σ hJ hi χ)
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
