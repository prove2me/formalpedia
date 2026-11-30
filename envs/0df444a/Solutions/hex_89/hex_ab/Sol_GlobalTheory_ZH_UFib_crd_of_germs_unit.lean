-- Prove2me | solution 1 for GlobalTheory.ZH.UFib.crd_of_germs_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T06:59:20.451079+00:00
-- url     : https://prove2.me/submissions/59a7e634-9f6a-4b46-957c-d9196e21a7ed

import Mathlib
import Definitions.hex_57.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HasWtZero
import Definitions.hex_aa.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SameCoordsOfGermsCommonUnit
import Theorems.hex_06.hex_e1.Thm_GlobalTheory_ZH_UFib_toStk_valR_gs
import Theorems.hex_c6.hex_fa.Thm_GlobalTheory_ZH_UFib_toStk_surjective
import Theorems.hex_67.hex_8c.Thm_GlobalTheory_ZH_RatModel_val_mul
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_e1.hex_76.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_top_le_iff_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH
attribute [local instance] SplitExt.free SplitExt.finite
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.UFib
namespace GlobalTheory.ZH.UFib
theorem _root_.solution : ∀ (k : Type) [Field k] (X Y : Scheme.{0}) (H : LB X) (H' : LB Y), H'.IsLB → ∀ (J : Type) (F : J → H.Sec) (σ : J → H'.Sec) (x : Sp k ⟶ X) (y : Sp k ⟶ Y), (∀ (z : Sp k) (l : H.ι) (l' : H'.ι), x z ∈ H.U l → y z ∈ H'.U l' → ∃ u : ((Sp k).presheaf.stalk z)ˣ, ∀ i, gs x z (H.U l) ((F i).f l) = u.val * gs y z (H'.U l') ((σ i).f l')) → ∀ v : J → k, GlobalTheory.ZH.Crd H F x v → GlobalTheory.ZH.Crd H' σ y v := by
  intro k _ X Y H H' hH' J F σ x y h v ⟨l, c, hl, hv⟩
  let z : Sp k := (⊥ : PrimeSpectrum k)
  obtain ⟨l', hl'⟩ := exists_chart hH' (y z)
  have hx := (top_le_iff_mem x _ z).1 hl
  obtain ⟨u, hu⟩ := h z l l' hx hl'
  obtain ⟨f, hf⟩ := toStk_surjective z u.val
  have f0 : f ≠ 0 := by
    rintro rfl
    rw [map_zero] at hf
    exact u.ne_zero hf.symm
  refine ⟨l', c * Units.mk0 f f0, (top_le_iff_mem y _ z).2 hl', fun j => ?_⟩
  rw [hv j, Units.val_mul, Units.val_mk0, _root_.mul_assoc]
  congr 1
  apply (toStk z).injective
  rw [map_mul, toStk_valR_gs x _ z hx, toStk_valR_gs y _ z hl', hf, hu j]
end GlobalTheory.ZH.UFib
