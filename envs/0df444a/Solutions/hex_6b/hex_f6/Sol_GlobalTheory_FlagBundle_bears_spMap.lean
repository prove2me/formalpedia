-- Prove2me | solution 1 for GlobalTheory.FlagBundle.bears_spMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T19:06:08.136759+00:00
-- url     : https://prove2.me/submissions/4f00157b-571a-44a3-9144-9e1d921d6327

import Definitions.hex_e9.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoBear
import Definitions.hex_f0.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PointsCarryCommonFlagSpectrumMapFieldExt
import Theorems.hex_37.hex_4c.Thm_GlobalTheory_FlagBundle_spMap_comp_apply_field
import Theorems.hex_c8.hex_db.Thm_GlobalTheory_FlagBundle_val_spMap_comp_field
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_32.hex_9d.Thm_GlobalTheory_FlagBundle_Mat_map_inv
import Theorems.hex_79.hex_75.Thm_GlobalTheory_FlagBundle_Mat_map_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.FlagBundle
open Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlagBundle
variable {F : Type} [Field F]
namespace GlobalTheory.FlagBundle
theorem _root_.solution {ι : Type} {m : ι → ℕ} {X Y : Var F} (S : Fr (ratOf Y) m m) (φ : X.Fn →ₐ[F] Y.Fn)
    (A : Mat m X.Fn) {k K : Type} [Field k] [Field K] (σ : k →+* K) (h : Mat m k) (p : Sp k ⟶ Y.X)
    (hb : Bears S φ A h p) : Bears S φ A (h.map σ) (spMap σ ≫ p) := by
  obtain ⟨A', hA', hP⟩ := hb
  refine ⟨A', ?_, ?_⟩
  · convert hA' using 2
    exact spMap_comp_apply_field σ p _ _
  have e : (A' * (A.map φ)⁻¹).map ((ratOf Y).val (spMap σ ≫ p)) =
      ((A' * (A.map φ)⁻¹).map ((ratOf Y).val p)).map σ := by
    funext τ
    ext i j
    exact val_spMap_comp_field (ratOf Y) σ p _
  rw [e, ← Mat.map_inv, ← Mat.map_mul]
  exact hP.map σ fun _ _ => trivial
end GlobalTheory.FlagBundle
