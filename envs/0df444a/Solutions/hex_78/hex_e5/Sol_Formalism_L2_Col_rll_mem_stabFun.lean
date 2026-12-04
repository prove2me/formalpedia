-- Prove2me | solution 1 for Formalism.L2.Col.rll_mem_stabFun
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:57:08.125237+00:00
-- url     : https://prove2.me/submissions/87455d81-9e73-43b6-bde8-a682899c6fa5

import Definitions.hex_68.hex_7f.Def_Formalism_LocalToGlobal_Columns_RecLevelLocT
import Definitions.hex_f5.hex_19.Def_Formalism_LocalToGlobal_Columns_RecLevelLocK
import Theorems.hex_5f.hex_93.Thm_Formalism_L2_Col_rll_col
import Theorems.hex_e2.hex_29.Thm_Formalism_L2_Col_rll_maps_Sh
import Theorems.hex_a4.hex_3d.Thm_Formalism_L2_Col_rll_sub_mem_Ker
import Theorems.hex_6e.hex_a2.Thm_Formalism_L2_Col_rll_dualV_eq
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f3.hex_07.Thm_Formalism_L2_Col_rll_baseKer_eq
import Theorems.hex_cf.hex_e6.Thm_Formalism_L2_Col_rll_stab_of_maps


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.DIV (Pl kP St redAt redFn resS)
open Formalism.UG Formalism.UG.P
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n] {ST : Finset (Pl E)} (SG : Finset (Pl E))
  (H : Subgroup (GLG E n SG)) {π : 𝓞 E} (v : HeightOneSpectrum (𝓞 F))
local notation "Rv" => E ⊗[F] v.adicCompletion F
local notation "ιv" => inclE (F := F) (E := E) (v.adicCompletion F)
local notation "𝒪v" => Formalism.BasicNotions.intV E v
local notation "pE" => algebraMap (𝓞 E) E π
variable (h : BasePi ST π)
include h
namespace Formalism.L2.Col
theorem _root_.solution {g : GL (Fin n) Rv}
    (hU : g ∈ UPts hc.sig (1 : Matrix (Fin n) (Fin n) E) (v.adicCompletion F)) (h1 : rowLocalCondition n π v g)
    (h2 : rowLocalCondition n π v g⁻¹) : g ∈ stabFun (baseDualV hc n ST v) (fLoc hc n ST v) := by
  have hcol := rll_col hc n v hU h2
  have hcol' := rll_col hc n v (Subgroup.inv_mem _ hU) (by rwa [inv_inv])
  have hstab : g ∈ stabGL (baseDualV hc n ST v) := by
    rw [rll_dualV_eq hc n v h]
    exact rll_stab_of_maps _ g (rll_maps_Sh n v h h1.1 hcol) (rll_maps_Sh n v h h2.1 hcol')
  refine ⟨hstab, fun x => ?_⟩
  have hx : x.1 ∈ Formalism.L2.Herm.locL v (rll_dLat n (star pE)) := by
    rw [← rll_dualV_eq hc n v h]; exact x.2
  have hk := rll_sub_mem_Ker n v h h1 hcol x.1 hx
  rw [← rll_baseKer_eq n h] at hk
  exact (Submodule.Quotient.eq _).2 hk
end Formalism.L2.Col
